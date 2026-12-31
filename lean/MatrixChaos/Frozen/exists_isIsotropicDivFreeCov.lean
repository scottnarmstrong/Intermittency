module

import MatrixChaos.Provider.exists_isIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov

/-! # `exists_isIsotropicDivFreeCov`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:209-212`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Non-vacuity of Assumption 3.1 (not a statement of the paper; it is
`exists_isotropic_divFree_gaussianField` read through `IsIsotropicDivFreeCov`). -/
theorem exists_isIsotropicDivFreeCov (hd : 2 ≤ d) :
    ∃ Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ, IsIsotropicDivFreeCov Q :=
  by exact MatrixChaos.Provider.exists_isIsotropicDivFreeCov hd

end MatrixChaos
