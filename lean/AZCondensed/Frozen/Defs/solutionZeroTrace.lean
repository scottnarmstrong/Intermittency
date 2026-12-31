module

public import AZCondensed.Frozen.existsUnique_isWeakSolution

/-! # `solutionZeroTrace` (Lemma 2.3) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `F(U, ξ, g, a) - ℓ_ξ ∈ H¹₀(U)`, where `F` is the Dirichlet map of Lemma 2.3. -/
def solutionZeroTrace [NeZero d] (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U)
    (a : CoeffField d) (ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U) :
    ZeroTraceSobolev U :=
  Classical.choose (existsUnique_isWeakSolution hU ha ξ g)

end

end AZCondensed
