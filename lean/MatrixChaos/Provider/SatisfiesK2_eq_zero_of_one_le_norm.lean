module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Kernel.K2

/-! Proof of `MatrixChaos.SatisfiesK2.eq_zero_of_one_le_norm`: a (K2) kernel vanishes outside
`B(0, 1)` (`01-statements.tex:327`). -/

public section

open MeasureTheory

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem SatisfiesK2.eq_zero_of_one_le_norm (_hd : 2 ≤ d) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {κ₀ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (h : SatisfiesK2 k₀ κ₀ φ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : 1 ≤ ‖z‖) : k₀ z = 0 := by
  exact Kernel.k2_eq_zero h hz

end MatrixChaos.Provider
