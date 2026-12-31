module

public import AnomalousScaling.Frozen.Defs.solutionFun

/-! # `IsContinuousRep`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:37`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `u` is the continuous representative of `F(U, ξ, 0; a) ∈ ℓ_ξ + H¹₀(U)`: continuous on `ℝ^d`,
equal to `ℓ_ξ` off `U`, and equal a.e. on `U` to AZ's `solutionFun`. -/
@[expose] def IsContinuousRep [NeZero d] (U : Set (Vec d))
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (a : CoeffField d)
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) (u : Vec d → ℝ) : Prop :=
  Continuous u ∧ (∀ x, x ∉ U → u x = vecDot ξ x) ∧
    u =ᵐ[volume.restrict U] TwoLevel.solutionFun U hU a ha ξ 0

end

end LagrangianIntermittency
