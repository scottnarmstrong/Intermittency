module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Slope

/-! # Chord slopes at the left end point of a convex function (Theorem 3.1(a))

Source: `sections/05-dimension.tex:34`. For a nonnegative convex function on `[1, b]` which vanishes at `1`, the chord
slopes `f(q)/(q - 1)` are nondecreasing and nonnegative, so `f` is nondecreasing and the right derivative at `1` exists
and is the infimum of the slopes. -/

public section

open Filter Topology Set

namespace ScalarMultifractal.Dimension.Lower

/-- **The right derivative at one** of a nonnegative convex function on `[1, b]` with `f(1) = 0`. -/
theorem convexOn_slopes_at_one {f : ℝ → ℝ} {b : ℝ} (hb : 1 < b) (hf : ConvexOn ℝ (Icc 1 b) f) (h1 : f 1 = 0)
    (h0 : ∀ q ∈ Icc 1 b, 0 ≤ f q) :
    MonotoneOn f (Icc 1 b) ∧ ∃ m : ℝ, Tendsto (fun q ↦ f q / (q - 1)) (𝓝[>] 1) (𝓝 m) ∧
      IsGLB ((fun q ↦ f q / (q - 1)) '' Ioc 1 b) m ∧ 0 ≤ m := by
  have hs {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) (hy : y ≤ b) : f x / (x - 1) ≤ f y / (y - 1) := by
    simpa [h1] using hf.secant_mono (left_mem_Icc.2 hb.le) ⟨hx.le, hxy.trans hy⟩ ⟨(hx.trans_le hxy).le, hy⟩
      hx.ne' (hx.trans_le hxy).ne' hxy
  have hnn : ∀ z ∈ (fun q ↦ f q / (q - 1)) '' Ioc 1 b, 0 ≤ z := by
    rintro _ ⟨q, hq, rfl⟩
    exact div_nonneg (h0 q ⟨hq.1.le, hq.2⟩) (sub_nonneg.2 hq.1.le)
  have hne : ((fun q ↦ f q / (q - 1)) '' Ioc 1 b).Nonempty := ⟨_, b, right_mem_Ioc.2 hb, rfl⟩
  have hglb := isGLB_csInf hne ⟨0, hnn⟩
  refine ⟨fun x hx y hy hxy ↦ ?_, _, tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩, hglb, hglb.2 hnn⟩
  · rcases hx.1.eq_or_lt with rfl | hx1
    · exact h1.trans_le (h0 y hy)
    · have hy1 := hx1.trans_le hxy
      have h := mul_le_mul (hs hx1 hxy hy.2) (sub_le_sub_right hxy 1) (sub_pos.2 hx1).le
        (div_nonneg (h0 y hy) (sub_pos.2 hy1).le)
      rwa [div_mul_cancel₀ _ (sub_pos.2 hx1).ne', div_mul_cancel₀ _ (sub_pos.2 hy1).ne'] at h
  · filter_upwards [Ioc_mem_nhdsGT hb] with q hq using ha.trans_le (hglb.1 ⟨q, hq, rfl⟩)
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxa⟩ := exists_lt_of_csInf_lt hne ha
    filter_upwards [Ioc_mem_nhdsGT hx.1] with q hq using (hs hq.1 hq.2 hx.2).trans_lt hxa

end ScalarMultifractal.Dimension.Lower
