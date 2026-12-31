module

public import AZCondensed.Frozen.Defs.solutionZeroTrace

/-! # `solutionGrad` (Lemma 2.3) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `∇F(U, ξ, g, a) = ξ + ∇(F - ℓ_ξ)` (Lemma 2.3), a representative on `U`. -/
def solutionGrad [NeZero d] (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U)
    (a : CoeffField d) (ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U) :
    Vec d → Vec d :=
  fun x ↦ ξ + hilbertVectorL2ToVectorL2
    (ZeroTraceSobolev.gradient (solutionZeroTrace U hU a ha ξ g)) x

end

end AZCondensed
