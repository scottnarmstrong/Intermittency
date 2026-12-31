module

public import IntermittentField.Genealogy.Hierarchical.Cmp
public import IntermittentField.Genealogy.Hierarchical.Anc
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Heights.Profile
import IntermittentField.Genealogy.Split.Main.Scales

/-! # The pair scales are those of `v ∧ w`, with probability close to one (`06:109-116`)

Under the reference law `P[|X_v - X_w|_∞ ≤ 3^{s(v ∧ w) - n}] ≤ 3^{-dn}`, so the offsets lie in `offGood n`
outside a set of reference probability at most `|𝔙|² 3^{-dn}` (`gnhier_ref_not_offGood_le`). The limit
heights `λ(v)` are nonnegative and nondecreasing down the tree (`gnhier_lam_mono`). Taking `n_N ≈ γ_N^{-1/2}`
and the sets `offGood n_N`, with `|H_m(l) - H_m(l')| ≤ γ |l - l'| log 3` (`e.gen.lip`), gives the sets `𝓡_N`
of offsets of reference probability tending to one on which the heights of all pair scales differ from
`λ(v ∧ w)` by `ε_N → 0` (`gnhier_regions`). -/

public section

open MeasureTheory ProbabilityTheory Function Homogenization Filter Topology
open scoped ENNReal

namespace IntermittentField

variable {d V : ℕ}

namespace SamplingTree

variable (S : SamplingTree d V)

theorem gnhier_exists_child {v w : Fin V} (hv : S.meet v w ≠ v) :
    ∃ v', v' ≠ S.root ∧ S.parent v' = S.meet v w ∧ S.IsAnc v' v ∧ ¬ S.IsAnc v' w := by
  classical
  obtain ⟨h1, h2, h3⟩ := S.gnhier_meet_spec v w
  have hex := h1
  set k := Nat.find hex with hk
  have hk0 : k ≠ 0 := fun h0 ↦ by
    have := Nat.find_spec hex
    rw [← hk, h0] at this
    exact hv this.symm
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hjk : S.parent (S.parent^[j] v) = S.meet v w := by
    rw [← Function.iterate_succ_apply' S.parent j v, ← hj]; exact Nat.find_spec hex
  set v' := S.parent^[j] v with hv'
  have hne : v' ≠ S.meet v w := fun h ↦ Nat.find_min hex (by omega : j < k) h
  have hroot : v' ≠ S.root := by
    rintro h
    exact hne (by rw [← hjk, h, S.parent_root])
  refine ⟨v', hroot, hjk, ⟨j, rfl⟩, fun hw ↦ ?_⟩
  have := h3 v' ⟨j, rfl⟩ hw
  rw [← hjk] at this
  exact absurd (S.scale_lt v' hroot) (not_lt.2 (S.gnhier_isAnc_scale_le this))

theorem gnhier_ae_box : ∀ᵐ ω ∂S.ref, ∀ t, t ≠ S.root → ‖ω t‖ ≤ (3 : ℝ) ^ S.scale (S.parent t) := by
  rw [ae_all_iff]
  intro t
  by_cases ht : t = S.root
  · exact Eventually.of_forall fun _ h ↦ absurd ht h
  have h0 : S.refLaw t (S.refBox t)ᶜ = 0 := by
    rw [refLaw, cond_apply (S.gnhier_measurableSet_refBox t)]
    simp
  have hb : ∀ᵐ b ∂S.refLaw t, ‖b‖ ≤ (3 : ℝ) ^ S.scale (S.parent t) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with b hb
    have : b ∈ S.refBox t := by simpa using hb
    simp only [refBox, ht, ite_false, Set.mem_Icc] at this
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ abs_le.2 ⟨this.1 i, this.2 i⟩
  exact ((Measure.quasiMeasurePreserving_eval S.refLaw t).ae hb).mono fun ω h _ ↦ h

/-- `P[|X_v - X_w|_∞ ≤ ε] ≤ (ε / 3^{s(v ∧ w)})^d` if `v ∧ w ∉ {v, w}`. -/
theorem gnhier_ref_close_le {v w : Fin V} (hv : S.meet v w ≠ v) {ε : ℝ} (hε : 0 < ε) :
    S.ref {ω | ‖S.pts ω v - S.pts ω w‖ ≤ ε} ≤
      ENNReal.ofReal ((ε / (3 : ℝ) ^ S.scale (S.meet v w)) ^ d) := by
  classical
  obtain ⟨v', hr, hp, hav, haw⟩ := S.gnhier_exists_child hv
  set B : Set (Fin V → Fin d → ℝ) := {ω | ‖S.pts ω v - S.pts ω w‖ ≤ ε} with hB
  have hBm : MeasurableSet B :=
    measurableSet_le (((S.gnhier_measurable_pts v).sub (S.gnhier_measurable_pts w)).norm)
      measurable_const
  have hinner : ∀ ω, ∫⁻ b, B.indicator 1 (update ω v' b) ∂S.refLaw v' ≤
      ENNReal.ofReal ((ε / (3 : ℝ) ^ S.scale (S.meet v w)) ^ d) := fun ω ↦ by
    set Z := S.pts (update ω v' 0) v - S.pts ω w with hZ
    have hfun : (fun b ↦ B.indicator (1 : (Fin V → Fin d → ℝ) → ℝ≥0∞) (update ω v' b)) =
        (Metric.closedBall (-Z) ε).indicator 1 := by
      funext b
      have : update ω v' b ∈ B ↔ b ∈ Metric.closedBall (-Z) ε := by
        simp only [hB, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
        rw [S.gnhier_pts_split _ hav, update_idem, update_self,
          S.gnhier_pts_update_of_not_isAnc _ _ _ haw, hZ, add_comm b]
        congr! 2; abel
      simp only [Set.indicator_apply, this, Pi.one_apply]
    rw [hfun, lintegral_indicator_one measurableSet_closedBall, refLaw,
      cond_apply (S.gnhier_measurableSet_refBox v'), gnhier_volume_refBox S hr, hp]
    refine (mul_le_mul' le_rfl (measure_mono Set.inter_subset_right)).trans ?_
    rw [Real.volume_pi_closedBall _ hε.le, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * ε), gnhier_ofReal_ratio (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_div_mul_left _ _ (two_ne_zero)]
  calc S.ref B = ∫⁻ ω, B.indicator 1 ω ∂S.ref := (lintegral_indicator_one hBm).symm
    _ = ∫⁻ ω, ∫⁻ b, B.indicator 1 (update ω v' b) ∂S.refLaw v' ∂S.ref :=
        gnhier_lintegral_update S.refLaw v' (measurable_one.indicator hBm)
    _ ≤ ∫⁻ _, ENNReal.ofReal ((ε / (3 : ℝ) ^ S.scale (S.meet v w)) ^ d) ∂S.ref :=
        lintegral_mono hinner
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **The offsets of the reference law lie in `offGood n` outside a set of probability at most
`|𝔙|² 3^{-dn}`.** -/
theorem gnhier_ref_not_offGood_le (n : ℕ) :
    S.ref {ω | S.off ω ∉ S.offGood n} ≤ (V * V : ℝ≥0∞) * ENNReal.ofReal (((3 : ℝ)⁻¹ ^ n) ^ d) := by
  classical
  let bad : Fin V → Fin V → Set (Fin V → Fin d → ℝ) := fun v w ↦
    {ω | S.meet v w ≠ v ∧ S.meet v w ≠ w ∧
      ‖S.pts ω v - S.pts ω w‖ ≤ (3 : ℝ) ^ (S.scale (S.meet v w) - n)}
  have hsub : {ω | S.off ω ∉ S.offGood n} ⊆ {ω | ¬ ∀ t, t ≠ S.root →
      ‖ω t‖ ≤ (3 : ℝ) ^ S.scale (S.parent t)} ∪ ⋃ v, ⋃ w, bad v w := by
    intro ω hω
    by_cases hbox : ∀ t, t ≠ S.root → ‖ω t‖ ≤ (3 : ℝ) ^ S.scale (S.parent t)
    · right
      by_contra hno
      refine hω (S.gnhier_off_mem_offGood n hbox fun v w hv hw ↦ ?_)
      rw [S.gnhier_off_sub]
      by_contra hle
      exact hno (Set.mem_iUnion.2 ⟨v, Set.mem_iUnion.2 ⟨w, hv, hw, not_lt.1 hle⟩⟩)
    · exact Or.inl hbox
  have hc : ∀ v w, S.ref (bad v w) ≤ ENNReal.ofReal (((3 : ℝ)⁻¹ ^ n) ^ d) := fun v w ↦ by
    by_cases h : S.meet v w ≠ v ∧ S.meet v w ≠ w
    · have := S.gnhier_ref_close_le h.1 (ε := (3 : ℝ) ^ (S.scale (S.meet v w) - n))
        (zpow_pos (by norm_num) _)
      refine le_trans (measure_mono fun ω hω ↦ hω.2.2) (this.trans (le_of_eq ?_))
      rw [zpow_sub₀ (by norm_num), zpow_natCast, inv_pow]
      congr 2
      field_simp
    · have : bad v w = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ h ⟨hω.1, hω.2.1⟩
      rw [this]; simp
  calc S.ref {ω | S.off ω ∉ S.offGood n}
      ≤ S.ref ({ω | ¬ ∀ t, t ≠ S.root → ‖ω t‖ ≤ (3 : ℝ) ^ S.scale (S.parent t)} ∪ ⋃ v, ⋃ w, bad v w) :=
        measure_mono hsub
    _ ≤ S.ref {ω | ¬ ∀ t, t ≠ S.root → ‖ω t‖ ≤ (3 : ℝ) ^ S.scale (S.parent t)} +
        S.ref (⋃ v, ⋃ w, bad v w) := measure_union_le _ _
    _ ≤ 0 + ∑ v, ∑ w, S.ref (bad v w) := by
        refine add_le_add (le_of_eq (ae_iff.1 S.gnhier_ae_box)) ?_
        exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun v _ ↦
          measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _v : Fin V, ∑ _w : Fin V, ENNReal.ofReal (((3 : ℝ)⁻¹ ^ n) ^ d) := by
        rw [zero_add]
        exact Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ hc v w
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end SamplingTree

theorem gnhier_lam_mono {cstar : ℝ} (hc : 0 < cstar) {γ ν : ℕ → ℝ} (hγ : ∀ N, 0 < γ N)
    (S : ℕ → SamplingTree d V) (hpar : ∀ N, (S N).parent = (S 0).parent) {lam : Fin V → ℝ}
    (hlim : ∀ v, Tendsto (fun N ↦ height (ν N) (γ N) cstar (S N).outer ((S N).scale v)) atTop
      (𝓝 (lam v))) :
    (∀ u v, (S 0).IsAnc u v → lam u ≤ lam v) ∧ ∀ v, 0 ≤ lam v := by
  refine ⟨fun u v h ↦ le_of_tendsto_of_tendsto' (hlim u) (hlim v) fun N ↦ ?_, fun v ↦
    ge_of_tendsto' (hlim v) fun N ↦ gnsplit_height_nonneg (hγ N) hc ((S N).scale_le v)⟩
  have h' : (S N).IsAnc u v := by simpa only [SamplingTree.IsAnc, hpar N] using h
  have := (height_sub_mem (ν := ν N) (hγ N) hc ((S N).gnhier_isAnc_scale_le h') ((S N).scale_le u)).1
  linarith

theorem gnhier_height_close {ν γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) {m a l : ℤ} {n : ℕ}
    (ha : a ≤ m - 2) (hl : l ≤ m - 2) (h1 : a - n ≤ l) (h2 : l ≤ a + 1) :
    |height ν γ cstar m l - height ν γ cstar m a| ≤ γ * (n + 1) * Real.log 3 := by
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_or_gt l a with h | h
  · obtain ⟨u1, u2⟩ := height_sub_mem (ν := ν) hγ hc h ha
    rw [abs_of_nonneg u1]
    refine u2.trans ?_
    have : (a : ℝ) - l ≤ n := by have := (Int.cast_le (R := ℝ)).2 h1; push_cast at this; linarith
    nlinarith [mul_nonneg hγ.le hlog]
  · obtain ⟨u1, u2⟩ := height_sub_mem (ν := ν) hγ hc h.le hl
    rw [abs_sub_comm, abs_of_nonneg u1]
    refine u2.trans ?_
    have : (l : ℝ) - a ≤ 1 := by have := (Int.cast_le (R := ℝ)).2 h2; push_cast at this; linarith
    nlinarith [mul_nonneg hγ.le hlog]

theorem gnhier_regions (hd : 1 ≤ d) {cstar : ℝ} (hc : 0 < cstar) {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {ν : ℕ → ℝ} (S : ℕ → SamplingTree d V)
    (hroot : ∀ N, (S N).root = (S 0).root) (hpar : ∀ N, (S N).parent = (S 0).parent)
    {lam : Fin V → ℝ} (hlim : ∀ v, Tendsto (fun N ↦ height (ν N) (γ N) cstar (S N).outer
      ((S N).scale v)) atTop (𝓝 (lam v))) :
    ∃ (ε δ : ℕ → ℝ) (𝓡 : ℕ → Set (Fin V → Fin d → ℝ)), Tendsto ε atTop (𝓝 0) ∧
      Tendsto δ atTop (𝓝 0) ∧ (∀ N, ∀ r ∈ 𝓡 N, r (S 0).root = 0) ∧
      (∀ N, ∀ r ∈ 𝓡 N, ∀ v w, |height (ν N) (γ N) cstar (S N).outer (pairScale (S N).outer (r v) (r w)
        ((S N).scale v) ((S N).scale w)) - lam ((S 0).meet v w)| ≤ ε N) ∧
      ∀ N, (S N).ref {ω | (S N).off ω ∉ 𝓡 N} ≤ ENNReal.ofReal (δ N) := by
  classical
  let n : ℕ → ℕ := fun N ↦ ⌈1 / Real.sqrt (γ N)⌉₊
  have hsq : Tendsto (fun N ↦ Real.sqrt (γ N)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      have := (Real.continuous_sqrt.tendsto 0).comp hγ0
      rwa [Real.sqrt_zero] at this, Eventually.of_forall fun N ↦ Real.sqrt_pos.2 (hγ N)⟩
  have hinv : Tendsto (fun N ↦ 1 / Real.sqrt (γ N)) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hsq).congr fun N ↦ by simp [one_div]
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.1
    (tendsto_atTop_mono (fun N ↦ Nat.le_ceil _) hinv)
  let a : ℕ → ℝ := fun N ↦ ∑ v, ∑ w, |height (ν N) (γ N) cstar (S N).outer
    ((S N).scale ((S 0).meet v w)) - lam ((S 0).meet v w)|
  have ha : Tendsto a atTop (𝓝 0) := by
    have : ∀ v w, Tendsto (fun N ↦ |height (ν N) (γ N) cstar (S N).outer
        ((S N).scale ((S 0).meet v w)) - lam ((S 0).meet v w)|) atTop (𝓝 0) := fun v w ↦ by
      simpa using ((hlim ((S 0).meet v w)).sub_const (lam ((S 0).meet v w))).abs
    simpa using tendsto_finsetSum _ fun v _ ↦ tendsto_finsetSum _ fun w _ ↦ this v w
  let b : ℕ → ℝ := fun N ↦ γ N * (n N + 1) * Real.log 3
  have hb : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ Real.sqrt (γ N) + 2 * γ N) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hγ0).add (hγ0.const_mul 2)
      simpa using this
    refine squeeze_zero (fun N ↦ by have := hγ N; positivity) (fun N ↦ ?_)
      (by simpa using h1.mul_const (Real.log 3))
    have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hs := Real.sqrt_pos.2 (hγ N)
    have hsq2 : Real.sqrt (γ N) * Real.sqrt (γ N) = γ N := Real.mul_self_sqrt (hγ N).le
    have : (n N : ℝ) ≤ 1 / Real.sqrt (γ N) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    refine mul_le_mul_of_nonneg_right ?_ hlog
    calc γ N * (n N + 1) ≤ γ N * (1 / Real.sqrt (γ N) + 2) := mul_le_mul_of_nonneg_left (by linarith) (hγ N).le
      _ = Real.sqrt (γ N) + 2 * γ N := by field_simp; nlinarith
  let δ : ℕ → ℝ := fun N ↦ V * V * (((3 : ℝ)⁻¹ ^ n N) ^ d)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have : Tendsto (fun N ↦ ((3 : ℝ)⁻¹ ^ n N) ^ d) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : d ≠ 0)] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num)).comp
          hn).pow d
    simpa [δ] using this.const_mul ((V : ℝ) * V)
  refine ⟨fun N ↦ a N + b N, δ, fun N ↦ {r | r (S 0).root = 0 ∧ ∀ v w, |height (ν N) (γ N) cstar
    (S N).outer (pairScale (S N).outer (r v) (r w) ((S N).scale v) ((S N).scale w)) -
      lam ((S 0).meet v w)| ≤ a N + b N}, by simpa using ha.add hb, hδ, fun N r hr ↦ hr.1,
    fun N r hr ↦ hr.2, fun N ↦ ?_⟩
  have hδN : ENNReal.ofReal (δ N) = (V * V : ℝ≥0∞) * ENNReal.ofReal (((3 : ℝ)⁻¹ ^ n N) ^ d) := by
    simp only [δ]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp
  rw [hδN]
  refine le_trans (measure_mono (t := {ω | (S N).off ω ∉ (S N).offGood (n N)}) fun ω hω hg ↦ hω ?_)
    ((S N).gnhier_ref_not_offGood_le (n N))
  refine ⟨by rw [← hroot N]; exact (S N).gnhier_off_root ω, fun v w ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hg v w
  rw [← (S 0).gnhier_meet_congr (hpar N) v w]
  have hcl := gnhier_height_close (ν := ν N) (hγ N) hc (m := (S N).outer) (n := n N)
    (l := pairScale (S N).outer ((S N).off ω v) ((S N).off ω w) ((S N).scale v) ((S N).scale w))
    ((S N).scale_le _) (min_le_left _ _) h1 h2
  have hsingle : |height (ν N) (γ N) cstar (S N).outer ((S N).scale ((S 0).meet v w)) -
      lam ((S 0).meet v w)| ≤ a N :=
    (Finset.single_le_sum (f := fun w ↦ |height (ν N) (γ N) cstar (S N).outer
      ((S N).scale ((S 0).meet v w)) - lam ((S 0).meet v w)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ w)).trans
      (Finset.single_le_sum (f := fun v ↦ ∑ w, |height (ν N) (γ N) cstar (S N).outer
        ((S N).scale ((S 0).meet v w)) - lam ((S 0).meet v w)|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v))
  rw [← (S 0).gnhier_meet_congr (hpar N) v w] at hsingle
  refine (abs_sub_le _ (height (ν N) (γ N) cstar (S N).outer ((S N).scale ((S N).meet v w))) _).trans ?_
  have hb' : b N = γ N * (n N + 1) * Real.log 3 := rfl
  show _ ≤ a N + b N
  linarith

end IntermittentField
