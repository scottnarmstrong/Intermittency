module

import AnomalousScaling.Provider.existsUnique_isWeakSolution
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.IsWeakSolution

/-! # `existsUnique_isWeakSolution` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- Well-definedness of `F(U, ξ, g; a)` (AZ Definition 3.2(a)); `d ≥ 1` (AZ: `d ≥ 2`), since for `d = 0`
every constant lies in `H¹₀` of the one-point space. -/
theorem existsUnique_isWeakSolution [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U) :
    ∃! w : ZeroTraceSobolev U, IsWeakSolution U a ξ g w :=
  by exact AnomalousScaling.Provider.existsUnique_isWeakSolution hU ha ξ g

end

end AnomalousScaling
