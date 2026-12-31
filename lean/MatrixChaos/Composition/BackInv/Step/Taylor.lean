module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Basic.ENNReal.Inv

/-! # Pointwise Taylor bounds against a weighted supremum

If `‖Df y‖ₑ ≤ Θ (1 + ‖y - z‖)²` for all `y` (as given by `weightedSup`) then
`‖f (z + h) - f z‖ₑ ≤ Θ ‖h‖ (1 + ‖h‖)²`, and with one more derivative the second-order Taylor
remainder is at most `Θ ‖h‖² (1 + ‖h‖)²`. The values are in `ℝ≥0∞` so that `Θ = ∞` is allowed.
Also two elementary `ℝ≥0∞` inequalities used to combine moments.
-/

public section

open scoped ENNReal

namespace MatrixChaos

private theorem norm_le_toReal_mul_of_enorm_le {F : Type*} [NormedAddCommGroup F] {a : F}
    {Θ : ℝ≥0∞} {c : ℝ} (hΘ : Θ ≠ ∞) (hc : 0 ≤ c) (h : ‖a‖ₑ ≤ Θ * ENNReal.ofReal c) :
    ‖a‖ ≤ Θ.toReal * c := by
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hΘ, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hc)] at h
  exact h

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- First-order bound: the increment of `f` along `h` against a weighted bound on `Df`. -/
theorem enorm_sub_le_of_weighted {f : E → F} (hf : Differentiable ℝ f) {Θ : ℝ≥0∞} (z h : E)
    (hΘ : ∀ y, ‖fderiv ℝ f y‖ₑ ≤ Θ * ENNReal.ofReal ((1 + ‖y - z‖) ^ 2)) :
    ‖f (z + h) - f z‖ₑ ≤ Θ * ENNReal.ofReal (‖h‖ * (1 + ‖h‖) ^ 2) := by
  by_cases hh : h = 0
  · simp [hh]
  by_cases hT : Θ = ∞
  · rw [hT, ENNReal.top_mul]
    · exact le_top
    · simp [hh]; positivity
  have hb : ∀ y ∈ Metric.closedBall z ‖h‖, ‖fderiv ℝ f y‖ ≤ Θ.toReal * (1 + ‖h‖) ^ 2 := by
    intro y hy
    have hy' : ‖y - z‖ ≤ ‖h‖ := by simpa [dist_eq_norm] using hy
    refine (norm_le_toReal_mul_of_enorm_le hT (by positivity) (hΘ y)).trans ?_
    gcongr
  have := (convex_closedBall z ‖h‖).norm_image_sub_le_of_norm_fderiv_le (x := z) (y := z + h)
    (fun y _ => hf y) hb (Metric.mem_closedBall_self (norm_nonneg h)) (by simp [dist_eq_norm])
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal (this.trans_eq ?_)
  simp only [add_sub_cancel_left]
  ring

/-- Second-order bound: the Taylor remainder of `f` along `h` against a weighted bound on `D²f`. -/
theorem enorm_taylor_le_of_weighted {f : E → F} (hf : ContDiff ℝ 2 f) {Θ : ℝ≥0∞} (z h : E)
    (hΘ : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ₑ ≤ Θ * ENNReal.ofReal ((1 + ‖y - z‖) ^ 2)) :
    ‖f (z + h) - f z - fderiv ℝ f z h‖ₑ ≤ Θ * ENNReal.ofReal (‖h‖ ^ 2 * (1 + ‖h‖) ^ 2) := by
  by_cases hh : h = 0
  · simp [hh]
  by_cases hT : Θ = ∞
  · rw [hT, ENNReal.top_mul]
    · exact le_top
    · simp [hh]; positivity
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hb2 : ∀ y ∈ Metric.closedBall z ‖h‖,
      ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ Θ.toReal * (1 + ‖h‖) ^ 2 * ‖y - z‖ := by
    intro y hy
    have hyz : ‖y - z‖ ≤ ‖h‖ := by simpa [dist_eq_norm] using hy
    have hseg : ∀ w ∈ Metric.closedBall z ‖y - z‖,
        ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ Θ.toReal * (1 + ‖h‖) ^ 2 := by
      intro w hw
      have hw' : ‖w - z‖ ≤ ‖h‖ := by
        have := hw; rw [Metric.mem_closedBall, dist_eq_norm] at this; exact this.trans hyz
      refine (norm_le_toReal_mul_of_enorm_le (F := E →L[ℝ] E →L[ℝ] F) hT
        (by positivity : (0 : ℝ) ≤ (1 + ‖w - z‖) ^ 2) (hΘ w)).trans ?_
      gcongr
    have := (convex_closedBall z ‖y - z‖).norm_image_sub_le_of_norm_fderiv_le (x := z) (y := y)
      (fun w _ => hf2 w) hseg (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
    simpa [sub_sub_cancel_left, mul_comm] using this
  have hb : ∀ y ∈ Metric.closedBall z ‖h‖,
      ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ Θ.toReal * (1 + ‖h‖) ^ 2 * ‖h‖ := fun y hy =>
    (hb2 y hy).trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hy)
      (mul_nonneg ENNReal.toReal_nonneg (by positivity)))
  have := (convex_closedBall z ‖h‖).norm_image_sub_le_of_norm_fderiv_le' (x := z) (y := z + h)
    (fun y _ => hf1 y) hb (Metric.mem_closedBall_self (norm_nonneg h)) (by simp [dist_eq_norm])
  simp only [add_sub_cancel_left] at this
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal (this.trans_eq ?_)
  ring

/-- Interpolation between two powers: `x^m ≤ t^m + t^{m-n} x^n` for `m ≤ n`, `t ≠ 0, ∞`. -/
theorem enn_pow_le_add_inv_mul {x t : ℝ≥0∞} {m n : ℕ} (hmn : m ≤ n) (ht0 : t ≠ 0) (ht : t ≠ ∞) :
    x ^ m ≤ t ^ m + (t ^ (n - m))⁻¹ * x ^ n := by
  rcases le_total x t with h | h
  · exact le_add_right (pow_le_pow_left' h m)
  · refine le_add_left ?_
    have h0 : t ^ (n - m) ≠ 0 := pow_ne_zero _ ht0
    have h1 : t ^ (n - m) ≠ ∞ := ENNReal.pow_ne_top ht
    rw [← ENNReal.mul_le_iff_le_inv h0 h1]
    calc t ^ (n - m) * x ^ m ≤ x ^ (n - m) * x ^ m := by gcongr
      _ = x ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn]

/-- Young's inequality `x y ≤ c x² + c⁻¹ y²` for `c ≠ 0, ∞`. -/
theorem enn_mul_le_mul_sq_add {x y c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    x * y ≤ c * x ^ 2 + c⁻¹ * y ^ 2 := by
  rcases le_total y (c * x) with h | h
  · exact le_add_right (by calc x * y ≤ x * (c * x) := by gcongr
                            _ = c * x ^ 2 := by ring)
  · refine le_add_left ?_
    have : x ≤ c⁻¹ * y := by
      rw [← ENNReal.mul_le_iff_le_inv hc0 hc]
      exact h
    calc x * y ≤ (c⁻¹ * y) * y := by gcongr
      _ = c⁻¹ * y ^ 2 := by ring

end MatrixChaos
