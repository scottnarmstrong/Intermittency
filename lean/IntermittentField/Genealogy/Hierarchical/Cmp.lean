module

public import IntermittentField.Genealogy.Hierarchical.Ref
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Genealogy.Hierarchical.Anc
public import IntermittentField.Frozen.Defs.pairScale
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Genealogy.Descent.Strip
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Comparison of the cell law with the reference law (`06:112-117`)

`gnhier_cmp`: for every `F ≥ 0` on cell tuples, `∫ F dπ ≤ (2·3^{K₁})^{d|𝔙|} E_ref[J(offsets)]`, where
`gnhierJ F r = ∫_{□_{m-2}} 1[x + r_v ∈ □_{m-2} ∀ v] F((cell of x + r_v)_v) dx / |□_{m-2}|`; `gnhierJ` does not
change when `r` is translated by `r_{v_0}` (`gnhierJ_eq`). If the increments lie in their boxes, the pair
scale of `v, w` is at most `s(v ∧ w) + 1`, and at least `s(v ∧ w) - n` unless `|X_v - X_w| ≤ 3^{s(v ∧ w) - n}`
(`gnhier_off_mem_offGood`). `hierX M m n (q, ω) v` is the pair (cell matrix, energy tensor) of the cell
`3^{n_v} q_v + □_{n_v}`. -/

public section

open MeasureTheory ProbabilityTheory Function AnomalousScaling Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d V : ℕ}

open Classical in
/-- The cell tuple of the points `x + r_v`, averaged over `x ∈ □_{m-2}` with `x + r_v ∈ □_{m-2}`. -/
@[expose] noncomputable def gnhierJ (m : ℤ) (n : Fin V → ℤ) (F : (Fin V → Fin d → ℤ) → ℝ≥0∞)
    (r : Fin V → Fin d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (if ∀ v, x + r v ∈ cube 0 (m - 2) then F (fun v ↦ cellOf (n v) (x + r v)) else 0)
    ∂volume[|cube 0 (m - 2)]

namespace SamplingTree

variable (S : SamplingTree d V)

/-- The offsets `X_v - X_root` of the points of the reference law. -/
@[expose] noncomputable def off (ω : Fin V → Fin d → ℝ) (v : Fin V) : Fin d → ℝ :=
  S.pts (update ω S.root 0) v

theorem gnhier_off_root (ω : Fin V → Fin d → ℝ) : S.off ω S.root = 0 := by
  simp [off, gnhier_pts_root]

theorem gnhier_pts_update_root (ω : Fin V → Fin d → ℝ) (b : Fin d → ℝ) (v : Fin V) :
    S.pts (update ω S.root b) v = b + S.off ω v := by
  rw [S.gnhier_pts_split _ (S.gnhier_isAnc_root v), update_idem, update_self, off, add_comm]

/-- **Comparison with the reference law.** -/
theorem gnhier_cmp {π : PMF (Fin V → Fin d → ℤ)} (hπ : S.IsSamplingLaw π) {Kb : ℕ}
    (hKb : S.buffer ≤ Kb) (F : (Fin V → Fin d → ℤ) → ℝ≥0∞) :
    ∫⁻ q, F q ∂π.toMeasure ≤ ENNReal.ofReal ((2 * 3 ^ Kb) ^ d) ^ V *
      ∫⁻ ω, gnhierJ S.outer S.scale F (S.off ω) ∂S.ref := by
  classical
  let cells : (Fin V → Fin d → ℝ) → Fin V → Fin d → ℤ := fun ω v ↦ cellOf (S.scale v) (S.pts ω v)
  let G : (Fin V → Fin d → ℝ) → ℝ≥0∞ := fun ω ↦
    if ∀ v, S.pts ω v ∈ cube 0 (S.outer - 2) then F (cells ω) else 0
  have hcells : Measurable cells := measurable_pi_iff.2 fun v ↦
    (gndesc_measurable_cellOf _).comp (S.gnhier_measurable_pts v)
  have hG : Measurable G := by
    refine Measurable.ite ?_ ((measurable_of_countable F).comp hcells) measurable_const
    have : {ω | ∀ v, S.pts ω v ∈ cube 0 (S.outer - 2)} =
        ⋂ v, (fun ω ↦ S.pts ω v) ⁻¹' cube 0 (S.outer - 2) := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun v ↦ (S.gnhier_measurable_pts v) (gnsplit_measurableSet_cube _ _)
  have hcq : ∀ q ω, ω ∈ S.evt q Finset.univ → cells ω = q := fun q ω hω ↦
    funext fun v ↦ cellOf_eq_of_mem (hω v (Finset.mem_univ v))
  have hE : ∀ q, π q ≠ 0 → ∀ ω ∈ S.evt q Finset.univ, G ω = F q := fun q hq ω hω ↦ by
    have hgood : ∀ v, S.pts ω v ∈ cube 0 (S.outer - 2) := fun v ↦
      (S.gnhier_dens hπ hKb hq).1 v (hω v (Finset.mem_univ v))
    simp only [G, hgood, implies_true, ite_true, hcq q ω hω]
  have hterm : ∀ q, F q * π q ≤ ENNReal.ofReal ((2 * 3 ^ Kb) ^ d) ^ V *
      ∫⁻ ω, (S.evt q Finset.univ).indicator G ω ∂S.ref := fun q ↦ by
    by_cases hq : π q = 0
    · simp [hq]
    calc F q * π q ≤ F q * (ENNReal.ofReal ((2 * 3 ^ Kb) ^ d) ^ V * S.ref (S.evt q Finset.univ)) :=
          mul_le_mul' le_rfl (S.gnhier_dens hπ hKb hq).2
      _ = ENNReal.ofReal ((2 * 3 ^ Kb) ^ d) ^ V * ∫⁻ ω, (S.evt q Finset.univ).indicator
            (fun _ ↦ F q) ω ∂S.ref := by
          rw [lintegral_indicator (S.gnhier_measurableSet_evt q _), lintegral_const,
            Measure.restrict_apply_univ]; ring
      _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono fun ω ↦ by
          by_cases hω : ω ∈ S.evt q Finset.univ
          · simp [Set.indicator_of_mem hω, hE q hq ω hω]
          · simp [hω])
  have hsum : ∀ ω, ∑' q, (S.evt q Finset.univ).indicator G ω ≤ G ω := fun ω ↦ by
    rw [tsum_eq_single (cells ω)]
    · exact Set.indicator_le_self' (fun _ _ ↦ zero_le) ω
    · intro q hq
      exact Set.indicator_of_notMem (fun h ↦ hq (hcq q ω h).symm) _
  have hJ : ∫⁻ ω, G ω ∂S.ref = ∫⁻ ω, gnhierJ S.outer S.scale F (S.off ω) ∂S.ref := by
    rw [show S.ref = Measure.pi S.refLaw from rfl, gnhier_lintegral_update S.refLaw S.root hG]
    refine lintegral_congr fun ω ↦ ?_
    have hR : S.refLaw S.root = volume[|cube 0 (S.outer - 2)] := by simp [refLaw, refBox]
    rw [gnhierJ, ← hR]
    refine lintegral_congr fun b ↦ ?_
    simp only [G, cells, S.gnhier_pts_update_root]
  calc ∫⁻ q, F q ∂π.toMeasure = ∑' q, F q * π q := by
        rw [lintegral_countable']
        simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    _ ≤ ∑' q, ENNReal.ofReal ((2 * 3 ^ Kb) ^ d) ^ V *
          ∫⁻ ω, (S.evt q Finset.univ).indicator G ω ∂S.ref := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal ((2 * 3 ^ Kb) ^ d) ^ V * ∫⁻ ω, ∑' q,
          (S.evt q Finset.univ).indicator G ω ∂S.ref := by
        rw [ENNReal.tsum_mul_left, lintegral_tsum fun q ↦
          (hG.indicator (S.gnhier_measurableSet_evt q _)).aemeasurable]
    _ ≤ ENNReal.ofReal ((2 * 3 ^ Kb) ^ d) ^ V * ∫⁻ ω, G ω ∂S.ref :=
        mul_le_mul' le_rfl (lintegral_mono hsum)
    _ = _ := by rw [hJ]

end SamplingTree

/-- The cell matrix and the energy tensor of the cell `3^{n_v} q_v + □_{n_v}`. -/
@[expose] noncomputable def hierX [NeZero d] (M : ABKModel d) (m : ℤ) (n : Fin V → ℤ)
    (p : (Fin V → Fin d → ℤ) × (ℤ → ShellField d)) (v : Fin V) : Mat d × Mat d :=
  (cubeMatrix M.nu_pos m 0 (cube (latticePt (n v) (p.1 v)) (n v)) p.2,
    energyTensor M m (cube (latticePt (n v) (p.1 v)) (n v)) p.2)

open Classical in
/-- The integrand of `gnhierJ`. -/
@[expose] noncomputable def gnhierH (m : ℤ) (n : Fin V → ℤ) (F : (Fin V → Fin d → ℤ) → ℝ≥0∞)
    (r : Fin V → Fin d → ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  if ∀ v, x + r v ∈ cube 0 (m - 2) then F (fun v ↦ cellOf (n v) (x + r v)) else 0

theorem gnhier_volume_cube_ne {l : ℤ} :
    volume (cube (0 : Fin d → ℝ) l) ≠ 0 ∧ volume (cube (0 : Fin d → ℝ) l) ≠ ⊤ := by
  rw [gnhier_volume_cube]
  exact ⟨pow_ne_zero _ (ENNReal.ofReal_pos.2 (zpow_pos (by norm_num) _)).ne',
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩

theorem gnhierJ_eq {m : ℤ} {n : Fin V → ℤ} {F : (Fin V → Fin d → ℤ) → ℝ≥0∞}
    {r : Fin V → Fin d → ℝ} {o : Fin V} (ho : r o = 0) (o' : Fin V) :
    ∫⁻ u, gnhierH m n F (fun v ↦ r v - r o') u =
      volume (cube (0 : Fin d → ℝ) (m - 2)) * gnhierJ m n F r := by
  classical
  have hm : MeasurableSet (cube (0 : Fin d → ℝ) (m - 2)) := gnsplit_measurableSet_cube _ _
  obtain ⟨h0, htop⟩ := gnhier_volume_cube_ne (d := d) (l := m - 2)
  have hsupp : ∀ x, gnhierH m n F r x =
      (cube (0 : Fin d → ℝ) (m - 2)).indicator (gnhierH m n F r) x := fun x ↦ by
    by_cases hx : x ∈ cube (0 : Fin d → ℝ) (m - 2)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      simp only [gnhierH]
      refine ite_eq_right_iff.2 fun h ↦ absurd (by simpa [ho] using h o) hx
  have h1 : ∫⁻ x, gnhierH m n F r x = ∫⁻ x, gnhierH m n F r x
      ∂volume.restrict (cube (0 : Fin d → ℝ) (m - 2)) := by
    rw [← lintegral_indicator hm]; exact lintegral_congr hsupp
  have h2 : ∫⁻ u, gnhierH m n F (fun v ↦ r v - r o') u = ∫⁻ x, gnhierH m n F r x := by
    rw [← lintegral_add_right_eq_self _ (r o')]
    refine lintegral_congr fun x ↦ ?_
    have e : ∀ v, x + r o' + (r v - r o') = x + r v := fun v ↦ by abel
    simp only [gnhierH, e]
  rw [h2, h1, gnhierJ, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 htop, one_mul]
  rfl

theorem gnhier_pairScale_le {m : ℤ} {x y : Fin d → ℝ} {a b l : ℤ}
    (h : max (max ((3 : ℝ) ^ a) ((3 : ℝ) ^ b)) ‖x - y‖ ≤ (3 : ℝ) ^ l) :
    pairScale m x y a b ≤ l := by
  refine (min_le_right _ _).trans (Int.ceil_le.2 ?_)
  rw [Real.logb_le_iff_le_rpow (by norm_num) (lt_max_of_lt_left (lt_max_of_lt_left
    (zpow_pos (by norm_num) _))), Real.rpow_intCast]
  exact h

theorem gnhier_le_pairScale {m : ℤ} {x y : Fin d → ℝ} {a b l : ℤ} (hl : l ≤ m - 2)
    (h : (3 : ℝ) ^ l ≤ max (max ((3 : ℝ) ^ a) ((3 : ℝ) ^ b)) ‖x - y‖) :
    l ≤ pairScale m x y a b := by
  refine le_min hl (Int.cast_le (R := ℝ) |>.1 (le_trans ?_ (Int.le_ceil _)))
  rw [Real.le_logb_iff_rpow_le (by norm_num) (lt_max_of_lt_left (lt_max_of_lt_left
    (zpow_pos (by norm_num) _))), Real.rpow_intCast]
  exact h

namespace SamplingTree

variable (S : SamplingTree d V)

theorem gnhier_meet_congr {S' : SamplingTree d V} (h : S'.parent = S.parent) (v w : Fin V) :
    S'.meet v w = S.meet v w := by
  have hA : ∀ u v, S'.IsAnc u v ↔ S.IsAnc u v := fun u v ↦ by simp only [IsAnc, h]
  obtain ⟨a1, a2, a3⟩ := S.gnhier_meet_spec v w
  obtain ⟨b1, b2, b3⟩ := S'.gnhier_meet_spec v w
  exact S'.gnhier_isAnc_antisymm ((hA _ _).2 (a3 _ ((hA _ _).1 b1) ((hA _ _).1 b2)))
    (b3 _ ((hA _ _).2 a1) ((hA _ _).2 a2))

theorem gnhier_norm_pts_sub_le {ω : Fin V → Fin d → ℝ}
    (hω : ∀ t, t ≠ S.root → ‖ω t‖ ≤ (3 : ℝ) ^ S.scale (S.parent t)) {u x : Fin V}
    (h : S.IsAnc u x) :
    ‖S.pts ω x - S.pts ω u‖ ≤ ((3 : ℝ) ^ (S.scale u + 1) - (3 : ℝ) ^ (S.scale x + 1)) / 2 := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing x with
  | zero => simp only [Function.iterate_zero, id] at hk; subst hk; simp
  | succ k ih =>
    by_cases hxu : x = u
    · subst hxu; simp
    have hx : x ≠ S.root := by
      rintro rfl
      exact hxu (by rw [← hk, S.gnhier_iterate_root])
    rw [Function.iterate_succ_apply] at hk
    have h1 := ih hk
    have hlt : S.scale x + 1 ≤ S.scale (S.parent x) := S.scale_lt x hx
    have h3 : (3 : ℝ) ^ (S.scale x + 1) ≤ (3 : ℝ) ^ S.scale (S.parent x) :=
      zpow_le_zpow_right₀ (by norm_num) hlt
    have h4 : (3 : ℝ) ^ (S.scale (S.parent x) + 1) = 3 * (3 : ℝ) ^ S.scale (S.parent x) := by
      rw [zpow_add_one₀ (by norm_num), mul_comm]
    have e : S.pts ω x - S.pts ω u = ω x + (S.pts ω (S.parent x) - S.pts ω u) := by
      rw [S.gnhier_pts_of_ne ω hx]; abel
    rw [e]
    calc _ ≤ ‖ω x‖ + ‖S.pts ω (S.parent x) - S.pts ω u‖ := norm_add_le _ _
      _ ≤ (3 : ℝ) ^ S.scale (S.parent x) +
          ((3 : ℝ) ^ (S.scale u + 1) - (3 : ℝ) ^ (S.scale (S.parent x) + 1)) / 2 :=
        add_le_add (hω x hx) h1
      _ ≤ _ := by rw [h4]; linarith

theorem gnhier_off_sub (ω : Fin V → Fin d → ℝ) (v w : Fin V) :
    S.off ω v - S.off ω w = S.pts ω v - S.pts ω w := by
  have h := fun x ↦ S.gnhier_pts_split ω (w := S.root) (v := x) (S.gnhier_isAnc_root x)
  rw [h v, h w]
  simp only [off]; abel

/-- The scales of the pair scales of the offsets `r` are those of `v ∧ w`, within `n` below and `1` above. -/
@[expose] def offGood (n : ℕ) : Set (Fin V → Fin d → ℝ) :=
  {r | ∀ v w, S.scale (S.meet v w) - n ≤ pairScale S.outer (r v) (r w) (S.scale v) (S.scale w) ∧
    pairScale S.outer (r v) (r w) (S.scale v) (S.scale w) ≤ S.scale (S.meet v w) + 1}

theorem gnhier_off_mem_offGood (n : ℕ) {ω : Fin V → Fin d → ℝ}
    (hω : ∀ t, t ≠ S.root → ‖ω t‖ ≤ (3 : ℝ) ^ S.scale (S.parent t))
    (hsep : ∀ v w, S.meet v w ≠ v → S.meet v w ≠ w →
      (3 : ℝ) ^ (S.scale (S.meet v w) - n) < ‖S.off ω v - S.off ω w‖) : S.off ω ∈ S.offGood n := by
  intro v w
  obtain ⟨h1, h2, -⟩ := S.gnhier_meet_spec v w
  set u := S.meet v w with hu
  have hsv := S.gnhier_isAnc_scale_le h1
  have hsw := S.gnhier_isAnc_scale_le h2
  have hpos : (0 : ℝ) < 3 ^ S.scale u := zpow_pos (by norm_num) _
  refine ⟨?_, ?_⟩
  · refine gnhier_le_pairScale (by linarith [S.scale_le u, (Int.natCast_nonneg n)]) ?_
    have hn := Int.natCast_nonneg n
    by_cases hv : u = v
    · exact (zpow_le_zpow_right₀ (by norm_num) (by rw [← hv]; linarith : S.scale u - n ≤ S.scale v)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    by_cases hw : u = w
    · exact (zpow_le_zpow_right₀ (by norm_num) (by rw [← hw]; linarith : S.scale u - n ≤ S.scale w)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    exact (hsep v w hv hw).le.trans (le_max_right _ _)
  · refine gnhier_pairScale_le (max_le (max_le ?_ ?_) ?_)
    · exact zpow_le_zpow_right₀ (by norm_num) (by linarith)
    · exact zpow_le_zpow_right₀ (by norm_num) (by linarith)
    · have e := fun x (hx : S.IsAnc u x) ↦ (S.gnhier_norm_pts_sub_le hω hx)
      have a := e v h1
      have b := e w h2
      have c : ‖S.pts ω v - S.pts ω w‖ ≤ ‖S.pts ω v - S.pts ω u‖ + ‖S.pts ω w - S.pts ω u‖ := by
        simpa only [norm_sub_rev (S.pts ω w)] using norm_sub_le_norm_sub_add_norm_sub
          (S.pts ω v) (S.pts ω u) (S.pts ω w)
      rw [S.gnhier_off_sub]
      have h3 : (0 : ℝ) < (3 : ℝ) ^ (S.scale v + 1) := zpow_pos (by norm_num) _
      have h4 : (0 : ℝ) < (3 : ℝ) ^ (S.scale w + 1) := zpow_pos (by norm_num) _
      linarith

end SamplingTree

end IntermittentField
