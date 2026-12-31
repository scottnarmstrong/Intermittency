module

import LagrangianIntermittency.Provider.dissipation_eq_sigmaBar_mul_vecDot_energyTensor
public import LagrangianIntermittency.Frozen.Defs.dissipation

/-! # `dissipation_eq_sigmaBar_mul_vecDot_energyTensor`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:39-47`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `01-statements.tex:46`: `D_Q[ξ] = σ̄_m ξ·𝕐_Q ξ` for a cube `Q ⊆ □_m` (from *The intermittent
field*'s `vecDot_energyTensor`). -/
theorem dissipation_eq_sigmaBar_mul_vecDot_energyTensor (M : ABKModel d) (m : ℤ) (q : Vec d)
    (k : ℤ) (hQ : cube q k ⊆ cube 0 m) (ξ : Vec d) (ω : ℤ → ShellField d) :
    dissipation M m (cube q k) ξ ω =
      sigmaBar M m * vecDot ξ (matVecMul (energyTensor M m (cube q k) ω) ξ) :=
  by exact LagrangianIntermittency.Provider.dissipation_eq_sigmaBar_mul_vecDot_energyTensor M m q k hQ ξ ω

end

end LagrangianIntermittency
