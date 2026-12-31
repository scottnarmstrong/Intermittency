module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Frozen.dissipation_eq_sigmaBar_mul_vecDot_energyTensor
import IntermittentField.Equipartition.Measurable
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # Measurability of the largest relative deviation (`01-statements.tex:476-480`)

`D_P[ξ] = σ̄_m ⟨ξ, 𝕐_P ξ⟩` is measurable (`equi_measurable_energyTensor`), and the maximum over
the finitely many cells is a countable supremum. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

theorem liequi_measurable_max {d : ℕ} (M : ABKModel d) {n m : ℤ} (hnm : n ≤ m) (ξ : Vec d) :
    Measurable fun ω : ℤ → ShellField d ↦ ⨆ y : cellIndex d n m,
      |dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m - 1| := by
  have := (finite_cellIndex d n m).to_subtype
  refine Measurable.iSup fun y ↦ ?_
  have hQ : cube (latticePt n y) n ⊆ cube (0 : Vec d) m := by
    simpa only [zero_add, latticePt] using (cube_cellPartition hnm (0 : Vec d)).2.1 y.1 y.2
  simp only [dissipation_eq_sigmaBar_mul_vecDot_energyTensor M m _ n hQ ξ]
  have hσ : sigmaBar M m ≠ 0 := (Annealed.sigmaBar M m).2.ne'
  simp only [mul_div_cancel_left₀ _ hσ]
  exact continuous_abs.measurable.comp ((equi_measurable_energyTensor M m n _ ξ hQ).sub_const 1)

end LagrangianIntermittency
