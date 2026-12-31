module

public import IntermittentField.Genealogy.Config.Tiles
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-! # The cells of the points `U^♯ + r_j` form a tuple chosen by the design (06:76)

`gnsplitU_lintegral`: for the law `gnsplitU` of the starting point, the tuple of cell centres
`(3^{n_j} z_j)_j` of the cells containing `U + r_j` has the law `designLaw` of `gnsplitDesign`
(a tile of `□_{s-2}` chosen uniformly, then a tuple `T` of the law of the design inside it):
for every `F`,
`E F((3^{n_j} cellOf n_j (U + r_j))_j) = |tiles|⁻¹ ∑_c ∑_T π(T) F((3^{n_*} c + 3^{n_j} T_j)_j)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d k : ℕ} {lp h s : ℤ} {n : Fin k → ℤ} {r : Fin k → Vec d}

/-- Re-indexing a lattice point to a coarser scale. -/
theorem gn_latticePt_add {n n' : ℤ} (hn : n ≤ n') (z : Fin d → ℤ) (w : Fin d → ℤ) :
    latticePt n ((3 ^ (n' - n).toNat : ℤ) • z + w) = latticePt n' z + latticePt n w := by
  have h3 : (3 : ℝ) ^ n' = 3 ^ n * ((3 ^ (n' - n).toNat : ℤ) : ℝ) := by
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
    congr 1
    ring
  funext i
  simp only [latticePt, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [h3]
  push_cast
  ring

private theorem gn_measurable_latticePt (n : ℤ) : Measurable (latticePt n : (Fin d → ℤ) → Vec d) :=
  measurable_of_countable _

/-- The law of `U^♯` is a probability measure. -/
theorem gnsplitU_isProbabilityMeasure (hh : 1 ≤ h) (hs : lp + h ≤ s - 2) :
    IsProbabilityMeasure (gnsplitU d lp h s) := by
  have := gnsplitNu_isProbabilityMeasure (d := d) (lp := lp) hh
  have hc : Nat.card (cellIndex d (lp + h) (s - 2)) = 3 ^ (d * (s - 2 - (lp + h)).toNat) := by
    rw [Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow hs]
  refine ⟨?_⟩
  rw [gnsplitU, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul]
  have : ∀ c : cellIndex d (lp + h) (s - 2),
      ((gnsplitNu d lp h).map fun W ↦ latticePt (lp + h) (c : Fin d → ℤ) + W) Set.univ = 1 := fun c ↦ by
    have hm : Measurable fun W : Vec d ↦ latticePt (lp + h) (c : Fin d → ℤ) + W :=
      measurable_const.add measurable_id
    rw [Measure.map_apply hm MeasurableSet.univ]
    simp
  simp only [this]
  have := Fintype.ofFinite (cellIndex d (lp + h) (s - 2))
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]
  refine ENNReal.inv_mul_cancel ?_ (ENNReal.natCast_ne_top _)
  rw [hc]
  positivity

/-- The integral of a function of the tuple of cells of `W + r_j`, `W` uniform on the core of a tile. -/
theorem gnsplitNu_lintegral_cells (hh : 1 ≤ h) (hn : ∀ j, n j ≤ lp) (hr : ∀ j, ‖r j‖ ≤ (3 : ℝ) ^ lp)
    (G : (Fin k → Fin d → ℤ) → ℝ≥0∞) :
    ∫⁻ W, G (fun j ↦ cellOf (n j) (W + r j)) ∂gnsplitNu d lp h =
      ∑' T : GnTup d n (lp + h), (gnsplitDesign hh hn hr).law T * G fun j ↦ (T j : Fin d → ℤ) := by
  have := gnsplitNu_isProbabilityMeasure (d := d) (lp := lp) hh
  have hcov : ∀ᵐ W ∂gnsplitNu d lp h, W ∈ ⋃ T : GnTup d n (lp + h), gnsplitEvent n r lp h T := by
    have hm : MeasurableSet (⋃ T : GnTup d n (lp + h), gnsplitEvent n r lp h T) :=
      MeasurableSet.iUnion fun T ↦ measurableSet_gnsplitEvent n r lp h T
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hm).2 (gnsplit_nu_superset hh (gnsplit_ball_subset hh hn hr))
  calc ∫⁻ W, G (fun j ↦ cellOf (n j) (W + r j)) ∂gnsplitNu d lp h
      = ∫⁻ W in ⋃ T : GnTup d n (lp + h), gnsplitEvent n r lp h T,
          G (fun j ↦ cellOf (n j) (W + r j)) ∂gnsplitNu d lp h := by
        rw [Measure.restrict_eq_self_of_ae_mem hcov]
    _ = ∑' T : GnTup d n (lp + h), ∫⁻ W in gnsplitEvent n r lp h T,
          G (fun j ↦ cellOf (n j) (W + r j)) ∂gnsplitNu d lp h :=
        lintegral_iUnion (fun T ↦ measurableSet_gnsplitEvent n r lp h T)
          (fun T T' hT ↦ disjoint_gnsplitEvent n r lp h hT) _
    _ = _ := by
        refine tsum_congr fun T ↦ ?_
        rw [setLIntegral_congr_fun (measurableSet_gnsplitEvent n r lp h T)
          (g := fun _ ↦ G fun j ↦ (T j : Fin d → ℤ)) fun W hW ↦ by
            simp only [gnsplitEvent, Set.mem_ofPred_eq] at hW
            simp only [hW]]
        rw [setLIntegral_const, mul_comm]
        rfl

/-- The tuple of cells of the points `U^♯ + r_j` is chosen by the design `gnsplitDesign` in the tile of a
uniformly chosen tile of `□_{s-2}` (06:76): for measurable `F` of the tuple of the cell centres. -/
theorem gnsplitU_lintegral (hh : 1 ≤ h) (hn : ∀ j, n j ≤ lp) (hr : ∀ j, ‖r j‖ ≤ (3 : ℝ) ^ lp)
    {F : (Fin k → Vec d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ U, F (fun j ↦ latticePt (n j) (cellOf (n j) (U + r j))) ∂gnsplitU d lp h s =
      ((Nat.card (cellIndex d (lp + h) (s - 2)) : ℝ≥0∞))⁻¹ *
        ∑' c : cellIndex d (lp + h) (s - 2), ∑' T : GnTup d n (lp + h),
          (gnsplitDesign hh hn hr).law T *
            F fun j ↦ latticePt (lp + h) (c : Fin d → ℤ) + latticePt (n j) (T j : Fin d → ℤ) := by
  have hmeas : Measurable fun U : Vec d ↦ F fun j ↦ latticePt (n j) (cellOf (n j) (U + r j)) :=
    hF.comp (Measurable.of_eval fun j ↦ (gn_measurable_latticePt _).comp
      ((gnsplit_measurable_cellOf _).comp (measurable_id.add_const _)))
  rw [gnsplitU, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
  congr 1
  refine tsum_congr fun c ↦ ?_
  have hm : Measurable fun W : Vec d ↦ latticePt (lp + h) (c : Fin d → ℤ) + W :=
    measurable_const.add measurable_id
  rw [lintegral_map hmeas hm]
  have : ∀ W : Vec d, F (fun j ↦ latticePt (n j) (cellOf (n j) ((latticePt (lp + h) (c : Fin d → ℤ) + W) + r j))) =
      (fun z : Fin k → Fin d → ℤ ↦ F fun j ↦ latticePt (lp + h) (c : Fin d → ℤ) + latticePt (n j) (z j))
        (fun j ↦ cellOf (n j) (W + r j)) := fun W ↦ by
    simp only [add_assoc]
    congr 1
    funext j
    rw [gnsplit_cellOf_lattice_add (by have := hn j; omega), gn_latticePt_add (by have := hn j; omega)]
  simp only [this]
  exact gnsplitNu_lintegral_cells hh hn hr fun z ↦ F fun j ↦ latticePt (lp + h) (c : Fin d → ℤ) + latticePt (n j) (z j)

end IntermittentField
