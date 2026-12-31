module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Kernel.K2

/-! Proof of `MatrixChaos.SatisfiesK2.nonneg`: a (K2) kernel is nonnegative
(`01-statements.tex:327`). -/

public section

open MeasureTheory

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem SatisfiesK2.nonneg (_hd : 2 ≤ d) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {κ₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (h : SatisfiesK2 k₀ κ₀ φ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ k₀ z := by
  exact Kernel.k2_nonneg h z

end MatrixChaos.Provider
