module

import MatrixChaos.Provider.SatisfiesK2_apply_zero
public import MatrixChaos.Frozen.Defs.SatisfiesK2

/-! # `SatisfiesK2.apply_zero`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:325-328`. -/

@[expose] public section

open MeasureTheory

namespace MatrixChaos

variable {d : ℕ}

/-- `01-statements.tex:327` (implicit in the notation `κ₀`): under (K2), `k₀(0) = κ₀`. -/
theorem SatisfiesK2.apply_zero (hd : 2 ≤ d) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {κ₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (h : SatisfiesK2 k₀ κ₀ φ) : k₀ 0 = κ₀ :=
  by exact MatrixChaos.Provider.SatisfiesK2.apply_zero hd h

end MatrixChaos
