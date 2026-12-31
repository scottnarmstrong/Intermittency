module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # A first-order Taylor remainder with a bound on the Hessian

For `f` of class `C²`, a ball of radius `R` and a bound `K` on `‖f''‖` there, the remainder
`f x' - f x - f'(x)(x' - x)` has norm at most `K ‖x' - x‖²` (twice the mean value inequality; used for
the Stratonovich correction of Kunita's sums, `sections/07-pf-composition.tex:3`).
-/

public section

open Set

namespace MatrixChaos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taylor remainder of order one on a ball. -/
theorem norm_taylor_remainder_le {f : E → E} (hf : ContDiff ℝ 2 f) {R K : ℝ}
    (hK : ∀ y, ‖y‖ ≤ R → ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K) {x x' : E} (hx : ‖x‖ ≤ R)
    (hx' : ‖x'‖ ≤ R) : ‖f x' - f x - fderiv ℝ f x (x' - x)‖ ≤ K * ‖x' - x‖ ^ 2 := by
  have hball : Convex ℝ (Metric.closedBall (0 : E) R) := convex_closedBall _ _
  have hseg : segment ℝ x x' ⊆ Metric.closedBall (0 : E) R :=
    hball.segment_subset (by simpa using hx) (by simpa using hx')
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero
  -- distance to `x` along the segment
  have hdist : ∀ y ∈ segment ℝ x x', ‖y - x‖ ≤ ‖x' - x‖ := by
    rintro y ⟨s, t, hs, ht, hst, rfl⟩
    have : s • x + t • x' - x = t • (x' - x) := by
      have hs' : s = 1 - t := by linarith
      rw [smul_sub, hs', sub_smul, one_smul]; abel
    rw [this, norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x hx)
  have hsK : ∀ z ∈ segment ℝ x x', ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ K := fun z hz =>
    hK z (by simpa using hseg hz)
  have hconv : Convex ℝ (segment ℝ x x') := convex_segment x x'
  have hxs : x ∈ segment ℝ x x' := left_mem_segment ℝ x x'
  -- the derivative moves slowly
  have hmove : ∀ y ∈ segment ℝ x x', ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ K * ‖x' - x‖ := fun y hy =>
    (hconv.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd2 z) hsK hxs hy).trans
      (mul_le_mul_of_nonneg_left (hdist y hy) hK0)
  have hg : ∀ z ∈ segment ℝ x x', HasFDerivAt (fun y => f y - fderiv ℝ f x y)
      (fderiv ℝ f z - fderiv ℝ f x) z := fun z _ =>
    (hd1 z).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt
  have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y => f y - fderiv ℝ f x y) (f' := fun z => fderiv ℝ f z - fderiv ℝ f x)
    (C := K * ‖x' - x‖) (fun z hz => (hg z hz).hasFDerivWithinAt) hmove hxs (right_mem_segment ℝ x x')
  have e : f x' - f x - fderiv ℝ f x (x' - x) =
      (f x' - fderiv ℝ f x x') - (f x - fderiv ℝ f x x) := by rw [map_sub]; abel
  rw [e, pow_two, ← mul_assoc]
  exact this.trans_eq (by ring)

end MatrixChaos
