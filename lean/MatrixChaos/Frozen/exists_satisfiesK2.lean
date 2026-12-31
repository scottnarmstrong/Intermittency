module

import MatrixChaos.Provider.exists_satisfiesK2
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.IsRadial

/-! # `exists_satisfiesK2`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:325-328`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory

namespace MatrixChaos

variable {d : ℕ}

/-- Non-vacuity of (K2) (not a statement of the paper): for every `κ₀ > 0` there is a radial kernel
which satisfies (K2). -/
theorem exists_satisfiesK2 (hd : 2 ≤ d) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ (k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2 k₀ κ₀ φ ∧ IsRadial φ :=
  by exact MatrixChaos.Provider.exists_satisfiesK2 hd hκ₀

end MatrixChaos
