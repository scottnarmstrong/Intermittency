module

public import LagrangianIntermittency.Frozen.Defs.heightError
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Frozen.height_eq_log_profile_div
import IntermittentField.Heights.Profile

/-! # Elementary facts on the height and on `B_R` (`e.height.BR`) -/

public section

namespace LagrangianIntermittency

open IntermittentField

/-- `B_R` is nondecreasing. -/
theorem liosc_heightError_mono {R : ℝ} (hR : 0 ≤ R) {x y : ℝ} (hxy : x ≤ y) :
    heightError R x ≤ heightError R y := by
  unfold heightError
  exact min_le_min (mul_le_mul_of_nonneg_left hxy (by linarith)) (by linarith)

/-- `B_R` is `(1 + R)`-Lipschitz on the right. -/
theorem liosc_heightError_add_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    heightError R (x + δ) ≤ heightError R x + (1 + R) * δ := by
  unfold heightError
  have h1 : (1 + R) * (x + δ) = (1 + R) * x + (1 + R) * δ := by ring
  have h2 : δ ≤ (1 + R) * δ := by nlinarith
  rcases le_total ((1 + R) * x) (x + 1 / 2 * Real.log (1 + R)) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith)

/-- `B_R(x) ≥ 0` for `R, x ≥ 0`. -/
theorem liosc_heightError_nonneg {R : ℝ} (hR : 0 ≤ R) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ heightError R x := by
  unfold heightError
  refine le_min (by positivity) ?_
  have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + R by linarith)
  linarith

/-- `H ≤ B_R(H)` for `R, H ≥ 0`. -/
theorem liosc_le_heightError {R : ℝ} (hR : 0 ≤ R) {x : ℝ} (hx : 0 ≤ x) : x ≤ heightError R x := by
  unfold heightError
  refine le_min (by nlinarith) ?_
  have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + R by linarith)
  linarith

/-- At the outer scale `k + 2` the height of scale `k` vanishes. -/
theorem liosc_height_self {ν γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) (k : ℤ) :
    height ν γ cstar (k + 2) k = 0 := by
  rw [height_eq_log_profile_div ν hγ hc (by omega)]
  push_cast
  rw [div_self (profile_pos hγ hc _).ne', Real.log_one]

end LagrangianIntermittency
