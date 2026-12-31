module

import MatrixChaos.Provider.SatisfiesK2_satisfiesK1
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.SatisfiesK2

/-! # `SatisfiesK2.satisfiesK1`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:325-328`. -/

@[expose] public section

open MeasureTheory

namespace MatrixChaos

variable {d : ℕ}

/-- `01-statements.tex:327`: a kernel which satisfies (K2) satisfies (K1). -/
theorem SatisfiesK2.satisfiesK1 (hd : 2 ≤ d) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {κ₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (h : SatisfiesK2 k₀ κ₀ φ) : SatisfiesK1 k₀ :=
  by exact MatrixChaos.Provider.SatisfiesK2.satisfiesK1 hd h

end MatrixChaos
