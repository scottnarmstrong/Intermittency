module

public import IntermittentField.Exponents.Joining.Main.Meas
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-!
# Joining, Step 2: the tiling average (08:226)

`E 𝒞_{w_0}(∇u^ν_0[ξ])` is the average over the children `v` of `w_0 = (I, 0, 0)` of depth `N₁` of `E 𝒞_v(∇u^ν_0[ξ])`
(`exjmain_tiling`), by (e.wt.tiling) (`windowCellMoment_eq_average_children`); the children are windows of scale `-N₁`
inside `□_0`, which is what the measurability of the moments needs.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The gradient `∇u^ν_0[ξ](ω)` of the solution in `□_0` (a notation for `solutionGrad`). -/
noncomputable abbrev exjGrad (M : ABKModel d) (ξ : Vec d) (ω : ℤ → ShellField d) : Vec d → Vec d :=
  solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0

/-- The children of the base window `(I, 0, 0)` of depth `N₁` and their cell moments. -/
theorem exjmain_tiling (M : ABKModel d) {N₁ N₂ : ℤ} (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂) (e' ξ : Vec d) (p : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (windowCellMoment (-(N₁ + N₂)) e' p (baseWindow d 0) (exjGrad M ξ ω)) ∂M.P.toMeasure =
      ((cellIndex d 0 N₁.toNat).ncard : ℝ≥0∞)⁻¹ *
        ∑ z ∈ (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ N₁.toNat by omega)).toFinset,
          ∫⁻ ω, ENNReal.ofReal (windowCellMoment (-(N₁ + N₂)) e' p (childWindow N₁.toNat (baseWindow d 0) z)
            (exjGrad M ξ ω)) ∂M.P.toMeasure := by
  have hfin := finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ N₁.toNat by omega)
  have hn : -(N₁ + N₂) + 2 ≤ (baseWindow d 0).scale - (N₁.toNat : ℤ) := by
    simp only [baseWindow, Int.toNat_of_nonneg (by omega : 0 ≤ N₁)]
    omega
  have hcard : (0 : ℝ) < ((cellIndex d 0 N₁.toNat).ncard : ℝ) := by
    rw [TwoLevel.ncard_cellIndex_eq_pow (by omega)]
    positivity
  have hmeas : ∀ z ∈ hfin.toFinset, Measurable fun ω : ℤ → ShellField d ↦ ENNReal.ofReal
      (windowCellMoment (-(N₁ + N₂)) e' p (childWindow N₁.toNat (baseWindow d 0) z) (exjGrad M ξ ω)) :=
    fun z hz ↦ ENNReal.measurable_ofReal.comp (exjmain_measurable_wcm M rfl
      (by simp only [childWindow, baseWindow]; omega)
      ((carrier_childWindow_subset (hfin.mem_toFinset.1 hz)).trans
        (by simp [baseWindow, Window.carrier, compare_rotCube_one])) e' ξ p)
  have hpt : ∀ ω : ℤ → ShellField d, ENNReal.ofReal (windowCellMoment (-(N₁ + N₂)) e' p (baseWindow d 0)
      (exjGrad M ξ ω)) = ((cellIndex d 0 N₁.toNat).ncard : ℝ≥0∞)⁻¹ * ∑ z ∈ hfin.toFinset, ENNReal.ofReal
        (windowCellMoment (-(N₁ + N₂)) e' p (childWindow N₁.toNat (baseWindow d 0) z) (exjGrad M ξ ω)) := by
    intro ω
    rw [windowCellMoment_eq_average_children hn, ENNReal.ofReal_div_of_pos hcard,
      finsum_mem_eq_finite_toFinset_sum _ hfin, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ ↦ windowCellMoment_nonneg _ _ _ _ _), ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  simp only [hpt]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast hcard.ne')), lintegral_finsetSum' _
    fun z hz ↦ (hmeas z hz).aemeasurable]

end IntermittentField
