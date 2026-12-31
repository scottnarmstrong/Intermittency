module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Kernel.K2

/-! Proof of `MatrixChaos.SatisfiesK2.apply_zero`: `k₀(0) = κ₀` (`01-statements.tex:327`). -/

public section

open MeasureTheory

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem SatisfiesK2.apply_zero (_hd : 2 ≤ d) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {κ₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (h : SatisfiesK2 k₀ κ₀ φ) : k₀ 0 = κ₀ := by
  exact Kernel.k2_apply_zero h

end MatrixChaos.Provider
