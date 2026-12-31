module

public import AnomalousScaling.Frozen.Defs.solutionZeroTrace

/-! # `TwoLevel.solutionFun`

`F(U, ξ, g; a)` as a function. It occurs in the bodies of `IntermittentField.chainOscillation` and
`IntermittentField.IsInviscidLimit` (*The intermittent field*). -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- `F(U, ξ, g; a) = ℓ_ξ + (F - ℓ_ξ)` as a function (a representative on `U`). -/
@[expose] noncomputable def solutionFun [NeZero d] (U : Set (Vec d))
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (a : CoeffField d)
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U) : Vec d → ℝ :=
  fun x ↦ vecDot ξ x + ZeroTraceSobolev.toL2 (solutionZeroTrace U hU a ha ξ g) x

end AnomalousScaling.TwoLevel
