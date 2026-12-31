module

public import IntermittentField.Frozen.Defs.chainOscillation
public import AnomalousScaling.Frozen.Defs.cellIndex
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Inviscid.Bridge.Measurability
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Model.Core.Facts

/-! # Measurability of the oscillation `ω ↦ M_j(Q)` (Proposition 4.3)

`h ↦ M(U; ℓ_ξ + h)` is continuous on `L²(V)` for `U ⊆ V` (*The intermittent field*'s
`exosc_continuous_oscillation`), and the solution depends measurably on the shells
(`ivbridge_measurable_solution`). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support

namespace LagrangianIntermittency

open IntermittentField

variable {d : ℕ}

/-- The cube of scale `j ≤ m - 2` centred at a cell of `□_{m-2}` lies in `□_m`. -/
theorem liosc_cube_subset {n m j : ℤ} (hj : j ≤ m - 2) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (m - 2)) : cube (latticePt n y) j ⊆ cube 0 m := by
  intro z hz
  rw [mem_cube_iff_norm_sub_lt] at hz ⊢
  have hc : ‖latticePt n y‖ < (3 : ℝ) ^ (m - 2) / 2 := by
    have : latticePt n y ∈ cube (0 : Vec d) (m - 2) := by
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, neg_zero, vadd_eq_add, zero_add]
      exact hy
    simpa only [mem_cube_iff_norm_sub_lt, sub_zero] using this
  have h1 : (3 : ℝ) ^ j ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) hj
  have h2 : (3 : ℝ) ^ (m - 2) * 9 = 3 ^ m := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1
    ring
  have h3 : (0 : ℝ) < 3 ^ (m - 2) := by positivity
  calc ‖z - 0‖ = ‖z‖ := by rw [sub_zero]
    _ ≤ ‖z - latticePt n y‖ + ‖latticePt n y‖ := norm_le_norm_sub_add _ _
    _ < 3 ^ j / 2 + 3 ^ (m - 2) / 2 := add_lt_add hz hc
    _ ≤ 3 ^ m / 2 := by nlinarith

/-- The oscillation of the solution on `U ⊆ □_m` is measurable in the shells. -/
theorem liosc_measurable_oscillation [NeZero d] (M : ABKModel d) (m : ℤ) {U : Set (Vec d)}
    (hm : MeasurableSet U) (hU : Bornology.IsBounded U) (hpos : 0 < (volume U).toReal)
    (hsub : U ⊆ cube 0 m) (ξ : Vec d) (l : ℤ) :
    Measurable fun ω : ℤ → ShellField d ↦ cubeOscillation U l (TwoLevel.solutionFun (cube 0 m)
      (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) := by
  have hs := ivbridge_measurable_solution (d := d) m ξ
  have hc := (exosc_continuous_oscillation hm hU hpos hsub ξ l).comp
    (ZeroTraceSobolev.toL2 (U := cube (0 : Vec d) m)).continuous
  exact (hc.comp_stronglyMeasurable
    (hs.comp_measurable ((measurable_const (a := (⟨M.nu, M.nu_pos⟩ : {v : ℝ // 0 < v}))).prodMk
      measurable_id))).measurable

/-- The oscillation `chainOscillation M m ξ n y j` of a cell of `□_{m-2}` is measurable. -/
theorem limomA_measurable_chainOscillation (M : ABKModel d) (m : ℤ) (ξ : Vec d) {n j : ℤ}
    (hj : j ≤ m - 2) {y : Fin d → ℤ} (hy : y ∈ cellIndex d n (m - 2)) :
    Measurable fun ω ↦ chainOscillation M m ξ n y j ω := by
  have := neZero_of_model M
  have hdom := cube_isDomain (latticePt n y) j
  have hpos : 0 < (volume (cube (latticePt n y) j)).toReal :=
    ENNReal.toReal_pos (hdom.1.measure_pos volume hdom.2.2).ne' hdom.2.1.measure_lt_top.ne
  exact liosc_measurable_oscillation M m (AnomalousScaling.measurableSet_cube _ _) hdom.2.1 hpos
    (liosc_cube_subset hj hy) ξ j

/-- The oscillation `chainOscillation M m ξ n y j` of a cell of `□_{m-2}` is a.e. measurable. -/
theorem liosc_aemeasurable_chainOscillation (M : ABKModel d) (m : ℤ) (ξ : Vec d) {n j : ℤ}
    (hj : j ≤ m - 2) {y : Fin d → ℤ} (hy : y ∈ cellIndex d n (m - 2)) :
    AEMeasurable (fun ω ↦ chainOscillation M m ξ n y j ω) M.P.toMeasure :=
  (limomA_measurable_chainOscillation M m ξ hj hy).aemeasurable

end LagrangianIntermittency
