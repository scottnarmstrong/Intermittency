module

public import IntermittentField.Genealogy.Hierarchical.Anc
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.Probability.ConditionalProbability
public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
public import IntermittentField.Frozen.Defs.SamplingTree_buffer
import IntermittentField.Genealogy.Descent.Strip
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Genealogy.Split.Basic
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-! # The reference law of the points of a sampling tree and the density bound (`06:112-114`)

Under `ref S` the coordinates `ω_w` are independent: `ω_root` is uniform in `□_{m-2}` and `ω_w` is uniform in
`[-3^{s(parent w)}, 3^{s(parent w)}]^d`, so that the points `pts S ω v` are those of the reference law. The
reference probability that the points lie in nested cells is at least the product of the volume ratios
(`gnhier_ref_lower`); the kernels of Definition 3.5 are at most `(2·3^{K₁})^d` times these ratios, so the cell
law is at most `(2·3^{K₁})^{d|𝔙|}` times the reference law (`gnhier_dens`). -/

public section

open MeasureTheory ProbabilityTheory Function AnomalousScaling Homogenization
open scoped ENNReal

namespace IntermittentField

variable {d V : ℕ}

namespace SamplingTree

variable (S : SamplingTree d V)

/-- The support of the reference law of the coordinate `w`. -/
@[expose] noncomputable def refBox (w : Fin V) : Set (Fin d → ℝ) :=
  if w = S.root then cube 0 (S.outer - 2) else
    Set.Icc (fun _ ↦ -(3 : ℝ) ^ S.scale (S.parent w)) (fun _ ↦ (3 : ℝ) ^ S.scale (S.parent w))

/-- The reference law of the coordinate `w`: uniform on `refBox w`. -/
@[expose] noncomputable def refLaw (w : Fin V) : Measure (Fin d → ℝ) := volume[|S.refBox w]

/-- The reference law of the increments. -/
@[expose] noncomputable def ref : Measure (Fin V → Fin d → ℝ) := Measure.pi S.refLaw

/-- The cell `3^{s(v)} q_v + □_{s(v)}`. -/
@[expose] noncomputable def cell (q : Fin V → Fin d → ℤ) (v : Fin V) : Set (Fin d → ℝ) :=
  cube (latticePt (S.scale v) (q v)) (S.scale v)

end SamplingTree

theorem gnhier_volume_cube (x : Fin d → ℝ) (l : ℤ) :
    volume (cube x l) = ENNReal.ofReal ((3 : ℝ) ^ l) ^ d := by
  have : cube x l = (fun h ↦ -x + h) ⁻¹' cube 0 l := by
    ext p
    simp only [Set.mem_preimage, gndesc_mem_cube_iff, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    exact forall_congr' fun i ↦ by rw [sub_zero, neg_add_eq_sub, abs_sub_comm]
  rw [this, measure_preimage_add, gndesc_strip_volume_cube]

theorem gnhier_cube_translate (y a : Fin d → ℝ) (l : ℤ) :
    y ∈ cube a l ↔ y - a ∈ cube 0 l := by
  simp only [gndesc_mem_cube_iff, Pi.sub_apply, Pi.zero_apply, sub_zero]

namespace SamplingTree

variable (S : SamplingTree d V)

theorem gnhier_measurableSet_cell (q : Fin V → Fin d → ℤ) (v : Fin V) :
    MeasurableSet (S.cell q v) := gnsplit_measurableSet_cube _ _

theorem gnhier_volume_refBox_root : volume (S.refBox S.root) =
    ENNReal.ofReal ((3 : ℝ) ^ (S.outer - 2)) ^ d := by
  simp only [refBox, ite_true, gndesc_strip_volume_cube]

theorem gnhier_volume_refBox {w : Fin V} (hw : w ≠ S.root) : volume (S.refBox w) =
    ENNReal.ofReal (2 * (3 : ℝ) ^ S.scale (S.parent w)) ^ d := by
  simp only [refBox, hw, ite_false, Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 2
  ring

theorem gnhier_refBox_pos (w : Fin V) :
    volume (S.refBox w) ≠ 0 ∧ volume (S.refBox w) ≠ ⊤ := by
  by_cases hw : w = S.root
  · subst hw
    rw [gnhier_volume_refBox_root]
    exact ⟨pow_ne_zero _ (by positivity), ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩
  · rw [gnhier_volume_refBox S hw]
    exact ⟨pow_ne_zero _ (by simp; positivity), ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩

theorem gnhier_measurableSet_refBox (w : Fin V) : MeasurableSet (S.refBox w) := by
  unfold refBox
  split_ifs
  · exact gnsplit_measurableSet_cube _ _
  · exact measurableSet_Icc

instance gnhier_isProb_refLaw (w : Fin V) : IsProbabilityMeasure (S.refLaw w) :=
  cond_isProbabilityMeasure_of_finite (S.gnhier_refBox_pos w).1 (S.gnhier_refBox_pos w).2

instance gnhier_isProb_ref : IsProbabilityMeasure S.ref := by
  unfold ref; infer_instance

/-- The law of the increment `w`, on a translate of a set `C` that stays in the support. -/
theorem gnhier_refLaw_translate (w : Fin V) (c : Fin d → ℝ) (C : Set (Fin d → ℝ))
    (h : (fun b ↦ c + b) ⁻¹' C ⊆ S.refBox w) :
    S.refLaw w ((fun b ↦ c + b) ⁻¹' C) = (volume (S.refBox w))⁻¹ * volume C := by
  rw [refLaw, cond_apply (S.gnhier_measurableSet_refBox w), Set.inter_eq_right.2 h,
    measure_preimage_add]

/-- `T` contains the parent of each of its non-root elements. -/
@[expose] def GClosed (T : Finset (Fin V)) : Prop := ∀ w ∈ T, w ≠ S.root → S.parent w ∈ T

/-- The points of the vertices of `T` lie in the cells `q`. -/
@[expose] def evt (q : Fin V → Fin d → ℤ) (T : Finset (Fin V)) : Set (Fin V → Fin d → ℝ) :=
  {ω | ∀ v ∈ T, S.pts ω v ∈ S.cell q v}

theorem gnhier_measurableSet_evt (q : Fin V → Fin d → ℤ) (T : Finset (Fin V)) :
    MeasurableSet (S.evt q T) := by
  have : S.evt q T = ⋂ v ∈ T, (fun ω ↦ S.pts ω v) ⁻¹' S.cell q v := by ext; simp [evt]
  rw [this]
  exact Finset.measurableSet_biInter T fun v _ ↦
    (S.gnhier_measurable_pts v) (S.gnhier_measurableSet_cell q v)

theorem gnhier_not_isAnc_parent {a : Fin V} (ha : a ≠ S.root) : ¬ S.IsAnc a (S.parent a) :=
  fun h ↦ absurd (S.scale_lt a ha) (not_lt.2 (S.gnhier_isAnc_scale_le h))

theorem gnhier_pts_update_self (ω : Fin V → Fin d → ℝ) (a : Fin V) (b : Fin d → ℝ) :
    S.pts (update ω a b) a = (if a = S.root then 0 else S.pts ω (S.parent a)) + b := by
  by_cases h : a = S.root
  · subst h; simp [gnhier_pts_root]
  · rw [S.gnhier_pts_of_ne _ h, S.gnhier_pts_update_of_not_isAnc _ _ _ (S.gnhier_not_isAnc_parent h)]
    simp [h, update_self]

/-- **Lower bound for the reference probability of the cells.** If the cells are nested and the
root cell lies in `□_{m-2}`, the reference probability that the points of a parent-closed set
`T` of vertices lie in their cells is at least the product of the volume ratios. -/
theorem gnhier_ref_lower (q : Fin V → Fin d → ℤ)
    (hnest : ∀ w, w ≠ S.root → S.cell q w ⊆ S.cell q (S.parent w))
    (hroot : S.cell q S.root ⊆ cube 0 (S.outer - 2)) (T : Finset (Fin V)) :
    S.GClosed T → ∏ w ∈ T, ((volume (S.refBox w))⁻¹ * volume (S.cell q w)) ≤
      S.ref (S.evt q T) := by
  classical
  refine Finset.induction_on_min_value S.scale
    (motive := fun T ↦ S.GClosed T → ∏ w ∈ T, ((volume (S.refBox w))⁻¹ * volume (S.cell q w)) ≤
      S.ref (S.evt q T)) T ?_ ?_
  · intro _
    simp [evt]
  intro a T ha hmin ih hcl
  have hclT : S.GClosed T := fun w hw hwr ↦ by
    rcases Finset.mem_insert.1 (hcl w (Finset.mem_insert_of_mem hw) hwr) with h | h
    · exact absurd (S.scale_lt w hwr) (not_lt.2 (h ▸ hmin w hw))
    · exact h
  rw [Finset.prod_insert ha]
  refine le_trans (mul_le_mul' le_rfl (ih hclT)) ?_
  have hnot : ∀ v ∈ T, ¬ S.IsAnc a v := fun v hv h ↦ by
    have hne : a ≠ v := fun h' ↦ ha (h' ▸ hv)
    exact absurd (S.gnhier_isAnc_scale_lt h hne) (not_lt.2 (hmin v hv))
  have key : ∀ ω, (volume (S.refBox a))⁻¹ * volume (S.cell q a) * (S.evt q T).indicator 1 ω ≤
      ∫⁻ b, (S.evt q (insert a T)).indicator 1 (update ω a b) ∂S.refLaw a := by
    intro ω
    by_cases hω : ω ∈ S.evt q T
    swap
    · simp [hω]
    set c : Fin d → ℝ := if a = S.root then 0 else S.pts ω (S.parent a) with hc
    have hmemiff : ∀ b, update ω a b ∈ S.evt q (insert a T) ↔ c + b ∈ S.cell q a := by
      intro b
      simp only [evt, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
      rw [S.gnhier_pts_update_self ω a b]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v hv ↦ ?_⟩⟩
      rw [S.gnhier_pts_update_of_not_isAnc _ _ _ (hnot v hv)]
      exact hω v hv
    have hfun : (fun b ↦ (S.evt q (insert a T)).indicator (1 : (Fin V → Fin d → ℝ) → ℝ≥0∞)
        (update ω a b)) = ((fun b ↦ c + b) ⁻¹' S.cell q a).indicator 1 := by
      funext b
      simp only [Set.indicator_apply, Set.mem_preimage, hmemiff b, Pi.one_apply]
    have hsub : (fun b ↦ c + b) ⁻¹' S.cell q a ⊆ S.refBox a := by
      intro b hb
      by_cases har : a = S.root
      · simp only [hc, har, ite_true, zero_add, Set.mem_preimage] at hb
        simp only [refBox, har, ite_true]
        exact hroot hb
      · have hpa : S.parent a ∈ T := by
          rcases Finset.mem_insert.1 (hcl a (Finset.mem_insert_self a T) har) with h | h
          · exact absurd (h ▸ S.scale_lt a har) (lt_irrefl _)
          · exact h
        have h1 := hnest a har hb
        have h2 : c ∈ S.cell q (S.parent a) := by simpa [hc, har] using hω _ hpa
        simp only [cell, gndesc_mem_cube_iff] at h1 h2
        simp only [refBox, har, ite_false, Set.mem_Icc]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> 
        · have e1 := abs_lt.1 (h1 i)
          have e2 := abs_lt.1 (h2 i)
          simp only [Pi.add_apply] at e1
          linarith
    rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one, hfun,
      lintegral_indicator_one ((S.gnhier_measurableSet_cell q a).preimage
        (measurable_const_add c)), S.gnhier_refLaw_translate a c _ hsub]
  have hmeasT := S.gnhier_measurableSet_evt q T
  have hmeasI := S.gnhier_measurableSet_evt q (insert a T)
  calc (volume (S.refBox a))⁻¹ * volume (S.cell q a) * S.ref (S.evt q T)
      = ∫⁻ ω, (volume (S.refBox a))⁻¹ * volume (S.cell q a) * (S.evt q T).indicator 1 ω ∂S.ref := by
        rw [lintegral_const_mul _ (measurable_one.indicator hmeasT), lintegral_indicator_one hmeasT]
    _ ≤ ∫⁻ ω, ∫⁻ b, (S.evt q (insert a T)).indicator 1 (update ω a b) ∂S.refLaw a ∂S.ref :=
        lintegral_mono key
    _ = ∫⁻ ω, (S.evt q (insert a T)).indicator 1 ω ∂S.ref :=
        (gnhier_lintegral_update S.refLaw a (measurable_one.indicator hmeasI)).symm
    _ = S.ref (S.evt q (insert a T)) := lintegral_indicator_one hmeasI

end SamplingTree

theorem gnhier_ofReal_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (d : ℕ) :
    (ENNReal.ofReal x ^ d)⁻¹ * ENNReal.ofReal y ^ d = ENNReal.ofReal ((y / x) ^ d) := by
  rw [← ENNReal.ofReal_pow hx.le, ← ENNReal.ofReal_pow hy.le,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), div_pow,
    div_eq_inv_mul]

theorem gnhier_inv_three_pow (n : ℕ) : (3 : ℝ≥0∞)⁻¹ ^ n = ENNReal.ofReal ((3 : ℝ)⁻¹ ^ n) := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

namespace SamplingTree

variable (S : SamplingTree d V)

theorem gnhier_cell_sub {w : Fin V} {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d (S.scale w) (S.scale (S.parent w))) (q : Fin V → Fin d → ℤ)
    (h : q w = (3 : ℤ) ^ (S.scale (S.parent w) - S.scale w).toNat • q (S.parent w) + z)
    (hlt : S.scale w ≤ S.scale (S.parent w)) : S.cell q w ⊆ S.cell q (S.parent w) := by
  intro y hy
  have hlat : latticePt (S.scale w) (q w) =
      latticePt (S.scale (S.parent w)) (q (S.parent w)) + latticePt (S.scale w) z := by
    ext i
    simp only [latticePt, h, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have : (3 : ℝ) ^ S.scale (S.parent w) =
        (3 : ℝ) ^ S.scale w * (3 : ℝ) ^ (S.scale (S.parent w) - S.scale w).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
      congr 1; ring
    rw [this]; push_cast; ring
  have hsub : cube (latticePt (S.scale w) z) (S.scale w) ⊆ cube 0 (S.scale (S.parent w)) := by
    have := Set.ext_iff.1 (gndesc_cellIndex_eq (d := d) hlt) z
    exact this.2 hz
  have hy' : y - latticePt (S.scale (S.parent w)) (q (S.parent w)) ∈
      cube (latticePt (S.scale w) z) (S.scale w) := by
    have : y ∈ cube (latticePt (S.scale (S.parent w)) (q (S.parent w)) +
        latticePt (S.scale w) z) (S.scale w) := hlat ▸ hy
    simpa [gndesc_mem_cube_iff, sub_sub] using this
  exact (gnhier_cube_translate _ _ _).2 (hsub hy')

theorem gnhier_kernel_nonroot (q : Fin V → Fin d → ℤ) {w : Fin V} (hw : w ≠ S.root)
    (hk : S.kernel q w ≠ 0) :
    ∃ z ∈ cellIndex d (S.scale w) (S.scale (S.parent w)),
      q w = (3 : ℤ) ^ (S.scale (S.parent w) - S.scale w).toNat • q (S.parent w) + z ∧
      (S.kernel q w = (3 : ℝ≥0∞)⁻¹ ^ (d * (S.scale (S.parent w) - S.scale w).toNat) ∨
        (S.kernel q w = 1 ∧ (S.scale (S.parent w) - S.scale w).toNat ≤ S.buffer)) := by
  rcases haddr : S.addr w with _ | a
  · simp only [kernel, hw, ite_false, haddr] at hk ⊢
    split_ifs at hk with hmem
    · exact ⟨_, hmem, (add_sub_cancel _ _).symm, Or.inl (by simp only [hmem, ite_true])⟩
    · exact absurd rfl hk
  · simp only [kernel, hw, ite_false, haddr] at hk ⊢
    split_ifs at hk with heq
    · refine ⟨a, S.addr_mem w a haddr, heq, Or.inr ⟨by simp only [heq, ite_true], ?_⟩⟩
      exact Finset.le_sup (f := fun w ↦ (S.scale (S.parent w) - S.scale w).toNat)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [haddr]⟩)
    · exact absurd rfl hk

theorem gnhier_kernel_root (q : Fin V → Fin d → ℤ) (hk : S.kernel q S.root ≠ 0) :
    q S.root ∈ cellIndex d (S.scale S.root) (S.outer - 2) ∧
      S.kernel q S.root = ((3 : ℝ≥0∞) ^ (d * (S.outer - 2 - S.scale S.root).toNat))⁻¹ := by
  simp only [kernel, ite_true] at hk ⊢
  split_ifs at hk with hmem
  · refine ⟨hmem, ?_⟩
    simp only [hmem, ite_true, Nat.card_coe_set_eq,
      TwoLevel.ncard_cellIndex_eq_pow (S.scale_le S.root), Nat.cast_pow, Nat.cast_ofNat]
  · exact absurd rfl hk

theorem gnhier_three_ratio {a b : ℤ} (h : a ≤ b) :
    (3 : ℝ) ^ a / (3 : ℝ) ^ b = (3 : ℝ)⁻¹ ^ (b - a).toNat := by
  rw [← zpow_sub₀ (by norm_num), ← zpow_natCast, Int.toNat_of_nonneg (by omega), inv_zpow']
  congr 1; ring

theorem gnhier_mass_root (q : Fin V → Fin d → ℤ) :
    (volume (S.refBox S.root))⁻¹ * volume (S.cell q S.root) =
      ((3 : ℝ≥0∞) ^ (d * (S.outer - 2 - S.scale S.root).toNat))⁻¹ := by
  rw [gnhier_volume_refBox_root, cell, gnhier_volume_cube,
    gnhier_ofReal_ratio (by positivity) (by positivity), gnhier_three_ratio (S.scale_le S.root),
    ← pow_mul, mul_comm, ENNReal.inv_pow, gnhier_inv_three_pow]

theorem gnhier_mass_nonroot (q : Fin V → Fin d → ℤ) {w : Fin V} (hw : w ≠ S.root) :
    (volume (S.refBox w))⁻¹ * volume (S.cell q w) = ENNReal.ofReal
      (((3 : ℝ)⁻¹ ^ (S.scale (S.parent w) - S.scale w).toNat / 2) ^ d) := by
  rw [gnhier_volume_refBox S hw, cell, gnhier_volume_cube,
    gnhier_ofReal_ratio (by positivity) (by positivity), mul_comm, ← div_div,
    gnhier_three_ratio (S.scale_lt w hw).le]

/-- One kernel is at most `(2·3^{K₁})^d` times the volume ratio. -/
theorem gnhier_kernel_le {Kb : ℕ} (hKb : S.buffer ≤ Kb) (q : Fin V → Fin d → ℤ) {w : Fin V}
    (hk : S.kernel q w ≠ 0) :
    S.kernel q w ≤ ENNReal.ofReal ((2 * 3 ^ Kb) ^ d) *
      ((volume (S.refBox w))⁻¹ * volume (S.cell q w)) := by
  have h1 : (1 : ℝ) ≤ 3 ^ Kb := one_le_pow₀ (by norm_num)
  by_cases hw : w = S.root
  · subst hw
    rw [(S.gnhier_kernel_root q hk).2, S.gnhier_mass_root]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (one_le_pow₀ (by linarith)))
  rw [S.gnhier_mass_nonroot q hw, ← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨z, -, -, hc⟩ := S.gnhier_kernel_nonroot q hw hk
  set u : ℝ := (3 : ℝ)⁻¹ ^ (S.scale (S.parent w) - S.scale w).toNat with hu
  have hu0 : 0 ≤ u := by positivity
  have hmul : (2 * 3 ^ Kb : ℝ) ^ d * (u / 2) ^ d = (3 ^ Kb * u) ^ d := by
    rw [← mul_pow]; congr 1; ring
  rw [hmul]
  rcases hc with hc | ⟨hc, hj⟩
  · rw [hc, gnhier_inv_three_pow, mul_comm, pow_mul]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left hu0 h1) d)
  · rw [hc]
    refine ENNReal.one_le_ofReal.2 (one_le_pow₀ ?_)
    calc (1 : ℝ) = 3 ^ Kb * (3 : ℝ)⁻¹ ^ Kb := by rw [← mul_pow]; norm_num
      _ ≤ 3 ^ Kb * u := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (hj.trans hKb)) (by positivity)

/-- **The cell law is at most `(2·3^{K₁})^{d|𝔙|}` times the reference law** (`06:112`), and the cells
of positive probability are nested and lie in `□_{m-2}`. -/
theorem gnhier_dens {π : PMF (Fin V → Fin d → ℤ)} (hπ : S.IsSamplingLaw π) {Kb : ℕ}
    (hKb : S.buffer ≤ Kb) {q : Fin V → Fin d → ℤ} (hq : π q ≠ 0) :
    (∀ v, S.cell q v ⊆ cube 0 (S.outer - 2)) ∧
      π q ≤ ENNReal.ofReal ((2 * 3 ^ Kb) ^ d) ^ V * S.ref (S.evt q Finset.univ) := by
  have hπq : π q = ∏ w, S.kernel q w := hπ q
  have hk : ∀ w, S.kernel q w ≠ 0 := fun w ↦ by
    rw [hπq] at hq; exact (Finset.prod_ne_zero_iff.1 hq) w (Finset.mem_univ w)
  have hnest : ∀ w, w ≠ S.root → S.cell q w ⊆ S.cell q (S.parent w) := fun w hw ↦ by
    obtain ⟨z, hz, hqw, -⟩ := S.gnhier_kernel_nonroot q hw (hk w)
    exact S.gnhier_cell_sub hz q hqw (S.scale_lt w hw).le
  have hroot : S.cell q S.root ⊆ cube 0 (S.outer - 2) := by
    have := Set.ext_iff.1 (gndesc_cellIndex_eq (d := d) (S.scale_le S.root)) (q S.root)
    exact this.2 (S.gnhier_kernel_root q (hk _)).1
  refine ⟨fun v ↦ ?_, ?_⟩
  · induction v using S.gnhier_induction with
    | hroot => exact hroot
    | hstep v hv ih => exact (hnest v hv).trans ih
  · calc π q = ∏ w, S.kernel q w := hπq
      _ ≤ ∏ w : Fin V, (ENNReal.ofReal ((2 * 3 ^ Kb) ^ d) *
          ((volume (S.refBox w))⁻¹ * volume (S.cell q w))) :=
        Finset.prod_le_prod fun w _ ↦ S.gnhier_kernel_le hKb q (hk w)
      _ = ENNReal.ofReal ((2 * 3 ^ Kb) ^ d) ^ V *
          ∏ w : Fin V, ((volume (S.refBox w))⁻¹ * volume (S.cell q w)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := mul_le_mul' le_rfl (S.gnhier_ref_lower q hnest hroot _ fun w _ _ ↦ Finset.mem_univ _)

end SamplingTree

end IntermittentField
