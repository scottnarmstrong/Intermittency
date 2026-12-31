module

public import LagrangianIntermittency.Frozen.Defs.dissipation
import IntermittentField.Frozen.vecDot_energyTensor

/-! Proof of the theorem `LagrangianIntermittency.dissipation_eq_sigmaBar_mul_vecDot_energyTensor`
(`sections/01-statements.tex:39-47`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

theorem dissipation_eq_sigmaBar_mul_vecDot_energyTensor (M : ABKModel d) (m : ℤ) (q : Vec d)
    (k : ℤ) (hQ : cube q k ⊆ cube 0 m) (ξ : Vec d) (ω : ℤ → ShellField d) :
    dissipation M m (cube q k) ξ ω =
      sigmaBar M m * vecDot ξ (matVecMul (energyTensor M m (cube q k) ω) ξ) := by
  have hσ : sigmaBar M m ≠ 0 := (Annealed.sigmaBar M m).2.ne'
  rw [vecDot_energyTensor M m q k hQ ω ξ, ← mul_assoc, mul_inv_cancel₀ hσ, one_mul]
  rfl

end LagrangianIntermittency.Provider
