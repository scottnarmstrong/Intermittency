module

import MatrixChaos.Provider.SatisfiesK2_eq_zero_of_one_le_norm
public import MatrixChaos.Frozen.Defs.SatisfiesK2

/-! # `SatisfiesK2.eq_zero_of_one_le_norm`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:325-328`. -/

@[expose] public section

open MeasureTheory

namespace MatrixChaos

variable {d : ℕ}

/-- `01-statements.tex:327`: a kernel which satisfies (K2) vanishes outside `B(0, 1)`. -/
theorem SatisfiesK2.eq_zero_of_one_le_norm (hd : 2 ≤ d) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {κ₀ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (h : SatisfiesK2 k₀ κ₀ φ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : 1 ≤ ‖z‖) : k₀ z = 0 :=
  by exact MatrixChaos.Provider.SatisfiesK2.eq_zero_of_one_le_norm hd h hz

end MatrixChaos
