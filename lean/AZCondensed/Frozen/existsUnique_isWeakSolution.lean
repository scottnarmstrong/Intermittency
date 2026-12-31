module

import AZCondensed.Provider.existsUnique_isWeakSolution
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import AZCondensed.Frozen.Defs.IsWeakSolution

/-! # `existsUnique_isWeakSolution` (Lemma 2.3) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- Existence and uniqueness of `F(U, ξ, g, a)` (Lemma 2.3): one `w ∈ H¹₀(U)` such that `ℓ_ξ + w` solves
`-∇·a∇u = ∇·g`. Stated for `d ≥ 1` (the paper has `d ≥ 2`); for `d = 0` uniqueness fails. Linearity and measurability
(Lemma 2.3) are not part of this statement. -/
theorem existsUnique_isWeakSolution [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U) :
    ∃! w : ZeroTraceSobolev U, IsWeakSolution U a ξ g w :=
  by exact AZCondensed.Provider.existsUnique_isWeakSolution hU ha ξ g

end

end AZCondensed
