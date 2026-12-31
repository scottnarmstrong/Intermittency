module

import MatrixChaos.Provider.SatisfiesK2_nonneg
public import MatrixChaos.Frozen.Defs.SatisfiesK2

/-! # `SatisfiesK2.nonneg`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:325-328`. -/

@[expose] public section

open MeasureTheory

namespace MatrixChaos

variable {d : ℕ}

/-- `01-statements.tex:327`: a kernel which satisfies (K2) is nonnegative. -/
theorem SatisfiesK2.nonneg (hd : 2 ≤ d) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {κ₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (h : SatisfiesK2 k₀ κ₀ φ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ k₀ z :=
  by exact MatrixChaos.Provider.SatisfiesK2.nonneg hd h z

end MatrixChaos
