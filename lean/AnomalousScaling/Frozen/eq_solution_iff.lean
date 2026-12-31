module

import AnomalousScaling.Provider.eq_solution_iff
public import AnomalousScaling.Frozen.Defs.solutionZeroTrace

/-! # `eq_solution_iff` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The characterization of `F(U, ξ, g; a)`: `w = F(U, ξ, g; a) - ℓ_ξ` iff `ℓ_ξ + w` solves. -/
theorem eq_solution_iff [NeZero d] (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (a : CoeffField d) (ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U)
    (w : ZeroTraceSobolev U) : w = solutionZeroTrace U hU a ha ξ g ↔ IsWeakSolution U a ξ g w :=
  by exact AnomalousScaling.Provider.eq_solution_iff U hU a ha ξ g w

end

end AnomalousScaling
