module

public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.dissipation
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.chainOscillation
import LagrangianIntermittency.Frozen.dissipation_eq_sigmaBar_mul_vecDot_energyTensor
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Similarity.Ratios.Third
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Equipartition.Measurable
import AnomalousScaling.Model.Core.Facts

/-!
# Measurability of the three ratios

`ω ↦ D_Q[ξ]`, `ω ↦ |𝔹_Q ξ|` and `ω ↦ M_j(Q)` are (a.e.) measurable in the shells, so the three
quotients of Proposition 3.10 are (`01-statements.tex:230–238`, `04:50`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02

namespace LagrangianIntermittency

variable {d : ℕ}

theorem liratio_measurable_dissipation (M : ABKModel d) (m n : ℤ) (x ξ : Vec d)
    (hQ : cube x n ⊆ cube 0 m) :
    Measurable fun ω ↦ dissipation M m (cube x n) ξ ω := by
  simp_rw [dissipation_eq_sigmaBar_mul_vecDot_energyTensor M m x n hQ ξ]
  exact (equi_measurable_energyTensor M m n x ξ hQ).const_mul _

theorem liratio_aemeasurable_cubeMatrix_norm (M : ABKModel d) (m n : ℤ) (x ξ : Vec d)
    (hQ : cube x n ⊆ cube 0 m) :
    haveI := neZero_of_model M
    AEMeasurable (fun ω ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube x n) ω) ξ))
      M.P.toMeasure := by
  have := neZero_of_model M
  have hc : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ξ) := by
    unfold vecNorm matVecMul
    fun_prop
  exact hc.measurable.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix M m 0 (AnomalousScaling.measurableSet_cube x n) hQ)

/-- `liosc_aemeasurable_chainOscillation` for the cube `Q̂ = y + □_{n+2}`, which lies in `□_m` only when
`n + 2 ≤ m`. -/
theorem liratio_aemeasurable_hatOscillation (M : ABKModel d) (m : ℤ) (ξ : Vec d) {n : ℤ}
    (hnm : n + 2 ≤ m) {y : Fin d → ℤ} (hy : y ∈ cellIndex d n (m - 2)) :
    AEMeasurable (fun ω ↦ chainOscillation M m ξ n y (n + 2) ω) M.P.toMeasure := by
  have := neZero_of_model M
  have hdom := cube_isDomain (latticePt n y) (n + 2)
  have hpos : 0 < (volume (cube (latticePt n y) (n + 2))).toReal :=
    ENNReal.toReal_pos (hdom.1.measure_pos volume hdom.2.2).ne' hdom.2.1.measure_lt_top.ne
  exact (liosc_measurable_oscillation M m (AnomalousScaling.measurableSet_cube _ _) hdom.2.1 hpos
    (liratio_hat_subset hnm hy) ξ (n + 2)).aemeasurable

end LagrangianIntermittency
