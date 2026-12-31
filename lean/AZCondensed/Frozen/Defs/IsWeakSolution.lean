module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `IsWeakSolution` (Lemma 2.3) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `ℓ_ξ + w`, `w ∈ H¹₀(U)`, solves `-∇·a∇u = ∇·g` weakly in `U`
(tested against `H¹₀(U)`). -/
def IsWeakSolution (U : Set (Vec d)) (a : CoeffField d) (ξ : Vec d) (g : VectorL2 U)
    (w : ZeroTraceSobolev U) : Prop :=
  ∀ v : ZeroTraceSobolev U,
    ∫ x in U, vecDot
        (matVecMul (a x) (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x) =
      -∫ x in U, vecDot (g x) (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)

end

end AZCondensed
