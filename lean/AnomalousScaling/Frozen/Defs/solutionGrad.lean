module

public import AnomalousScaling.Frozen.Defs.solutionZeroTrace

/-! # `solutionGrad` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `∇F(U, ξ, g; a) = ξ + ∇(F - ℓ_ξ)`, a representative on `U`. -/
def solutionGrad [NeZero d] (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (a : CoeffField d) (ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U) :
    Vec d → Vec d :=
  fun x ↦ ξ + hilbertVectorL2ToVectorL2
    (ZeroTraceSobolev.gradient (solutionZeroTrace U hU a ha ξ g)) x

end

end AnomalousScaling
