module

public import AnomalousScaling.Frozen.existsUnique_isWeakSolution

/-! # `solutionZeroTrace` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `F(U, ξ, g; a) - ℓ_ξ ∈ H¹₀(U)`: the zero-trace part of the solution operator of
AZ Definition 3.2(a). -/
def solutionZeroTrace [NeZero d] (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (a : CoeffField d) (ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U) :
    ZeroTraceSobolev U :=
  Classical.choose (existsUnique_isWeakSolution hU ha ξ g)

end

end AnomalousScaling
