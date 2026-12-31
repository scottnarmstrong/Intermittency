module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The second-order Taylor remainder on a ball

`‖f(z + e) - f z - Df(z) e‖ ≤ M ‖e‖²` when `‖D²f‖ ≤ M` on a ball containing the segment (two
applications of the mean value inequality on the ball `B(z, ‖e‖)`).
-/

public section

namespace MatrixChaos

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Second-order Taylor remainder.** If `f` is `C²` and `‖D²f(y)‖ ≤ M` for `‖y‖ ≤ R`, then
`‖f(z + e) - f z - Df(z) e‖ ≤ M ‖e‖²` whenever `‖z‖ + ‖e‖ ≤ R`. -/
theorem norm_taylor_remainder_le_of_iteratedFDeriv_two {f : E → F} (hf : ContDiff ℝ 2 f)
    {z e : E} {R M : ℝ} (hz : ‖z‖ + ‖e‖ ≤ R) (hM : ∀ y, ‖y‖ ≤ R → ‖iteratedFDeriv ℝ 2 f y‖ ≤ M) :
    ‖f (z + e) - f z - fderiv ℝ f z e‖ ≤ M * ‖e‖ ^ 2 := by
  set s := Metric.closedBall z ‖e‖ with hs
  have hsR (y : E) (hy : y ∈ s) : ‖y‖ ≤ R := by
    have := norm_le_of_mem_closedBall hy
    have := norm_sub_norm_le y z
    linarith [norm_nonneg e]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (by linarith [norm_nonneg e]))
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero
  have hD2 (y : E) : ‖fderiv ℝ (fderiv ℝ f) y‖ = ‖iteratedFDeriv ℝ 2 f y‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have hconv : Convex ℝ s := convex_closedBall z ‖e‖
  have hzs : z ∈ s := Metric.mem_closedBall_self (norm_nonneg e)
  have hlip (y : E) (hy : y ∈ s) : ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ M * ‖e‖ := by
    have := hconv.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ f) (C := M) (x := z) (y := y)
      (fun x _ => hd2 x) (fun x hx => (hD2 x).le.trans (hM x (hsR x hx))) hzs hy
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [← dist_eq_norm]
    exact hy
  have hg : ∀ y, HasFDerivAt (fun y => f y - fderiv ℝ f z y)
      (fderiv ℝ f y - fderiv ℝ f z) y := fun y =>
    (hd1 y).hasFDerivAt.sub (fderiv ℝ f z).hasFDerivAt
  have hmain := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun y => f y - fderiv ℝ f z y)
    (f' := fun y => fderiv ℝ f y - fderiv ℝ f z) (C := M * ‖e‖)
    (fun y _ => (hg y).hasFDerivWithinAt) hlip hzs
    (show z + e ∈ s by simp [hs])
  have e1 : f (z + e) - fderiv ℝ f z (z + e) - (f z - fderiv ℝ f z z) =
      f (z + e) - f z - fderiv ℝ f z e := by
    rw [map_add]; abel
  rw [e1, add_sub_cancel_left] at hmain
  calc _ ≤ _ := hmain
    _ = _ := by ring

end MatrixChaos
