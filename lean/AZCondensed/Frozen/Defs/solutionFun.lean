module

public import AZCondensed.Frozen.Defs.solutionZeroTrace

/-! # `solutionFun` (Lemma 2.3) -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace AZCondensed

variable {d : ℕ}

/-- `F(U, ξ, g, a)` of Lemma 2.3 as a function: `ℓ_ξ` plus the zero-trace part. Used in the increments quantity
(9.10). -/
@[expose] noncomputable def solutionFun [NeZero d] (U : Set (Vec d))
    (hU : IsOpen U ∧ Bornology.IsBounded U) (a : CoeffField d)
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U) : Vec d → ℝ :=
  fun x ↦ vecDot ξ x + ZeroTraceSobolev.toL2 (solutionZeroTrace U hU a ha ξ g) x

end AZCondensed
