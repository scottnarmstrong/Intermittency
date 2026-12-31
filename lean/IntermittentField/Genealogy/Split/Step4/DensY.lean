module

public import IntermittentField.Genealogy.Split.Start.Product
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Genealogy.Config.Cells
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Descent.Strip
import IntermittentField.Genealogy.Split.Start.Dens

/-! # The law of `Y_𝔠` (Step 4 of Lemma 9.2, `06:87`)

`Y = x - z(x)`, `z + □_{t-2}` the cell of scale `t - 2` containing `x` (`gnsplitY`). If `x` has a density at most
`K |□_{m-2}|⁻¹` on `□_{m-2}`, then `Y` has a density at most `K |□_{t-2}|⁻¹` on `□_{t-2}` (`gnsplit_law_Y_le`),
and `Y ∈ □_{t-2}` a.s.; under `P[· | 𝓔]` with `P[𝓔] ≥ 1/2` the density at most doubles (`gnsplit_dens_Y`). -/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The two forms of the density bound agree: `K / |□_s| = K 3^{-d s}`. -/
theorem gnsplit_coeff_eq (K : ℝ) (s : ℤ) :
    ENNReal.ofReal K / volume (cube (0 : Vec d) s) = ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * s))) := by
  have h3 : (0 : ℝ) < 3 ^ s := zpow_pos (by norm_num) _
  rw [gndesc_strip_volume_cube, ← ENNReal.ofReal_pow h3.le, ← ENNReal.ofReal_div_of_pos (pow_pos h3 d)]
  congr 1
  rw [← zpow_natCast, ← zpow_mul, zpow_neg, div_eq_mul_inv]
  congr 3
  ring

/-- The half-open cell `{y | cellOf n y = 0}` differs from `□_n` by a null set. -/
private theorem gnsplit_vol_cell_zero (n : ℤ) (A : Set (Vec d)) :
    volume (A ∩ {y | cellOf n y = 0}) ≤ volume (A ∩ cube (0 : Vec d) n) := by
  set a : ℝ := (3 : ℝ) ^ n / 2
  have hz : {y : Vec d | cellOf n y = 0} ⊆ cube (0 : Vec d) n ∪ ⋃ i, {y | y i = -a} := fun y hy ↦ by
    have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
    have hc : ∀ i, -a ≤ y i ∧ y i < a := fun i ↦ by
      have := congrFun hy i
      simp only [cellOf, Pi.zero_apply, round_eq, Int.floor_eq_zero_iff, Set.mem_Ico] at this
      obtain ⟨h1, h2⟩ := this
      have hq : y i = y i / 3 ^ n * 3 ^ n := by field_simp
      simp only [a]
      constructor <;> nlinarith
    by_cases hy' : ∃ i, y i = -a
    · obtain ⟨i, hi⟩ := hy'
      exact Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
    · push Not at hy'
      refine Or.inl ?_
      rw [gndesc_strip_cube]
      exact fun i _ ↦ ⟨lt_of_le_of_ne (hc i).1 (hy' i).symm, (hc i).2⟩
  have hnull : volume (⋃ i, {y : Vec d | y i = -a}) = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    have : {y : Vec d | y i = -a} = Set.univ.pi fun j ↦ if j = i then {-a} else Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h j
        split_ifs with hj
        · subst hj; exact h
        · trivial
      · intro h
        simpa using h i
    rw [this, volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  calc volume (A ∩ {y | cellOf n y = 0}) ≤ volume (A ∩ cube (0 : Vec d) n ∪ ⋃ i, {y : Vec d | y i = -a}) :=
        measure_mono (fun y hy ↦ by
          rcases hz hy.2 with h | h
          · exact Or.inl ⟨hy.1, h⟩
          · exact Or.inr h)
    _ ≤ volume (A ∩ cube (0 : Vec d) n) + 0 := (measure_union_le _ _).trans (by rw [hnull])
    _ = _ := add_zero _

private theorem gnsplit_cellOf_sub (n : ℤ) (x : Vec d) :
    cellOf n (x - latticePt n (cellOf n x)) = 0 := by
  have h := gnsplit_cellOf_lattice_add (le_refl n) (cellOf n x) (x - latticePt n (cellOf n x))
  rw [add_sub_cancel] at h
  have h0 : ((3 ^ (n - n).toNat : ℤ) • cellOf n x : Fin d → ℤ) = cellOf n x := by simp
  rw [h0] at h
  exact (add_eq_left.1 h.symm)

/-- The preimage of `A` under `x ↦ x - z(x)` in `□_M` is the union of `#cells` translates of `A ∩ {cell 0}`. -/
private theorem gnsplit_vol_Y_preimage {n M : ℤ} (hnM : n ≤ M) (A : Set (Vec d)) :
    volume {x | x ∈ cube (0 : Vec d) M ∧ x - latticePt n (cellOf n x) ∈ A} ≤
      3 ^ (d * (M - n).toNat) * volume (A ∩ cube (0 : Vec d) n) := by
  classical
  have hfin := finite_cellIndex d n M
  have hsub : {x | x ∈ cube (0 : Vec d) M ∧ x - latticePt n (cellOf n x) ∈ A} ⊆
      ⋃ w ∈ hfin.toFinset, (fun x ↦ x - latticePt n w) ⁻¹' (A ∩ {y | cellOf n y = 0}) := by
    intro x ⟨hx, hxA⟩
    simp only [Set.mem_iUnion]
    exact ⟨cellOf n x, hfin.mem_toFinset.2 (gndesc_cellOf_mem hnM hx), hxA, gnsplit_cellOf_sub n x⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have : ∀ w ∈ hfin.toFinset, volume ((fun x ↦ x - latticePt n w) ⁻¹' (A ∩ {y | cellOf n y = 0})) ≤
      volume (A ∩ cube (0 : Vec d) n) := fun w _ ↦ by
    have := measure_preimage_add_right (volume : Measure (Vec d)) (-latticePt n w) (A ∩ {y | cellOf n y = 0})
    simp only [← sub_eq_add_neg] at this
    rw [this]
    exact gnsplit_vol_cell_zero n A
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin, TwoLevel.ncard_cellIndex_eq_pow hnM]
  simp

theorem gnsplit_measurable_Y (t : ℤ) : Measurable (gnsplitY (d := d) t) :=
  measurable_id.sub ((measurable_of_countable (fun z : Fin d → ℤ ↦ latticePt (t - 2) z)).comp
    (gnsplit_measurable_cellOf (t - 2)))

/-- **The law of `Y`**: if `ν ≤ (K/|□_{m-2}|) Leb|_{□_{m-2}}`, `t ≤ m`, then `ν.map (gnsplitY t)` is at most
`(K/|□_{t-2}|) Leb|_{□_{t-2}}`. -/
theorem gnsplit_law_Y_le {ν : Measure (Vec d)} {K : ℝ} {m t : ℤ} (ht : t ≤ m)
    (hdens : ν ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) (m - 2))) •
      volume.restrict (cube (0 : Vec d) (m - 2))) :
    ν.map (gnsplitY t) ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) (t - 2))) •
      volume.restrict (cube (0 : Vec d) (t - 2)) := by
  have hmeas := gnsplit_measurable_Y (d := d) t
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [Measure.map_apply hmeas hA]
  refine (hdens _).trans ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hmeas hA), Measure.restrict_apply hA]
  have e : gnsplitY (d := d) t ⁻¹' A ∩ cube (0 : Vec d) (m - 2) =
      {x | x ∈ cube (0 : Vec d) (m - 2) ∧ x - latticePt (t - 2) (cellOf (t - 2) x) ∈ A} := by
    ext x; simp [gnsplitY, and_comm]
  rw [e]
  refine (mul_le_mul_right (gnsplit_vol_Y_preimage (by omega) A) _).trans ?_
  set N : ℝ≥0∞ := 3 ^ (d * (m - 2 - (t - 2)).toNat) with hN
  have hN0 : N ≠ 0 := pow_ne_zero _ (by norm_num)
  have hNt : N ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hV : volume (cube (0 : Vec d) (m - 2)) = N * volume (cube (0 : Vec d) (t - 2)) := by
    simp only [gndesc_strip_volume_cube]
    have : ENNReal.ofReal ((3 : ℝ) ^ (m - 2)) = 3 ^ (m - 2 - (t - 2)).toNat * ENNReal.ofReal ((3 : ℝ) ^ (t - 2)) := by
      rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
      congr 2; ring
    rw [this, mul_pow, hN, ← pow_mul, mul_comm (m - 2 - (t - 2)).toNat d]
  have hV0 : volume (cube (0 : Vec d) (t - 2)) ≠ 0 := by
    rw [gndesc_strip_volume_cube]; positivity
  have hVt : volume (cube (0 : Vec d) (t - 2)) ≠ ⊤ := by
    rw [gndesc_strip_volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [← mul_assoc, hV, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hN0) (Or.inl hNt)]
  refine le_of_eq ?_
  calc (N⁻¹ * (volume (cube (0 : Vec d) (t - 2)))⁻¹ * ENNReal.ofReal K) * N * volume (A ∩ cube (0 : Vec d) (t - 2))
      = (N⁻¹ * N) * ((volume (cube (0 : Vec d) (t - 2)))⁻¹ * ENNReal.ofReal K) * volume (A ∩ cube (0 : Vec d) (t - 2)) := by
        ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hN0 hNt, one_mul]

/-- (b) `x - z(x) ∈ □_{t-2}` almost surely, for `x = U + r` with `U ∼ μ` (the boundary of the cell is null). -/
theorem gnsplit_ae_Y_mem {μ : Measure (Vec d)} {K : ℝ} {m t : ℤ} (ht : t ≤ m)
    (hdens : μ ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) (m - 2))) •
      volume.restrict (cube (0 : Vec d) (m - 2)))
    (r : Vec d) (hr : ∀ᵐ u ∂μ, u + r ∈ cube (0 : Vec d) (m - 2)) :
    ∀ᵐ u ∂μ, gnsplitY t (u + r) ∈ cube (0 : Vec d) (t - 2) := by
  have h := gnsplit_law_Y_le ht (gnsplit_map_add_dens hdens r hr)
  have hc := gnsplit_measurableSet_cube (d := d) 0 (t - 2)
  have h0 : (μ.map (· + r)).map (gnsplitY t) (cube (0 : Vec d) (t - 2))ᶜ = 0 := by
    refine le_antisymm ((h _).trans ?_) zero_le
    simp [Measure.restrict_apply hc.compl]
  rw [Measure.map_apply (gnsplit_measurable_Y t) hc.compl,
    Measure.map_apply (measurable_add_const r) ((gnsplit_measurable_Y t) hc.compl)] at h0
  exact measure_eq_zero_iff_ae_notMem.1 h0 |>.mono fun u hu ↦ by simpa using hu

/-- (a) the law of `Y = x - z(x)` under `μ[· | 𝓔]`, `x = U + r`, has density at most `2K |□_{t-2}|⁻¹` once
`μ[𝓔] ≥ 1/2` (`06:88`). -/
theorem gnsplit_dens_Y {μ : Measure (Vec d)} {K : ℝ} {m t : ℤ} (ht : t ≤ m)
    (hdens : μ ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m - 2)))) •
      volume.restrict (cube (0 : Vec d) (m - 2)))
    (r : Vec d) (hr : ∀ᵐ u ∂μ, u + r ∈ cube (0 : Vec d) (m - 2)) {E : Set (Vec d)}
    (hE : 1 / 2 ≤ μ E) :
    (ProbabilityTheory.cond μ E).map (fun u ↦ gnsplitY t (u + r)) ≤
      ENNReal.ofReal (2 * K * (3 : ℝ) ^ (-((d : ℤ) * (t - 2)))) • volume.restrict (cube (0 : Vec d) (t - 2)) := by
  have hY : Measurable fun u : Vec d ↦ gnsplitY t (u + r) := (gnsplit_measurable_Y t).comp (measurable_add_const r)
  have h1 := gnsplit_law_Y_le ht (gnsplit_map_add_dens (gnsplit_dens_of_frozen hdens) r hr)
  rw [gnsplit_coeff_eq] at h1
  have h2 : (μ.map fun u ↦ gnsplitY t (u + r)) ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (t - 2)))) •
      volume.restrict (cube (0 : Vec d) (t - 2)) := by
    rwa [Measure.map_map (gnsplit_measurable_Y t) (measurable_add_const r)] at h1
  have h3 : (μ E)⁻¹ ≤ 2 := by
    calc (μ E)⁻¹ ≤ (1 / 2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 hE
      _ = 2 := by simp
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul]
  calc (μ E)⁻¹ • (μ.restrict E).map (fun u ↦ gnsplitY t (u + r))
      ≤ (μ E)⁻¹ • μ.map (fun u ↦ gnsplitY t (u + r)) :=
        by
        refine Measure.le_iff.2 fun A hA ↦ ?_
        simp only [Measure.smul_apply, smul_eq_mul]
        exact mul_le_mul_right (Measure.map_mono Measure.restrict_le_self hY A) _
    _ ≤ (2 : ℝ≥0∞) • μ.map (fun u ↦ gnsplitY t (u + r)) := by
        refine Measure.le_iff.2 fun A hA ↦ ?_
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr
    _ ≤ (2 : ℝ≥0∞) • (ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (t - 2)))) •
          volume.restrict (cube (0 : Vec d) (t - 2))) := by
        refine Measure.le_iff.2 fun A hA ↦ ?_
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr
        exact h2 A
    _ = _ := by
        rw [smul_smul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  exact hY.aemeasurable

end IntermittentField
