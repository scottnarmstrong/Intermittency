module

import MatrixChaos.Provider.exists_satisfiesK2Radius
public import MatrixChaos.Frozen.Defs.SatisfiesK2Radius

/-! # `exists_satisfiesK2Radius`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:483`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Non-vacuity of `SatisfiesK2Radius` (not a statement of the paper): for `κ₀ > 0` and `R > 0`
there is a kernel which satisfies (K2) with constant `κ₀` and support radius `R`. -/
theorem exists_satisfiesK2Radius (hd : 1 ≤ d) {κ₀ R : ℝ} (hκ₀ : 0 < κ₀) (hR : 0 < R) :
    ∃ k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2Radius k₀ κ₀ φ R :=
  by exact MatrixChaos.Provider.exists_satisfiesK2Radius hd hκ₀ hR

end MatrixChaos
