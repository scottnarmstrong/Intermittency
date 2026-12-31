module

public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith

/-! # One-sided derivatives of a convex function near a parabola

If `f` is convex and `|f(q) - c q (q - 1)| ≤ ε`, its one-sided derivatives are within
`c δ + 2ε/δ` of `c (2q - 1)`, and the mass `f'_+(s) - f'_-(r)` of `f''` on `[r, s]` is within twice
that of `2c (s - r)` (`sections/10-typical.tex:66`, Step 3). -/

public section

open Set

namespace ScalarMultifractal.Convex.Stieltjes

variable {S : Set ℝ} {f : ℝ → ℝ} {c ε δ x : ℝ}

/-- Every `t ∈ [f'_-(x), f'_+(x)]` is within `c δ + 2ε/δ` of `c (2x - 1)`, if `f` is within `ε` of
`c q (q - 1)` at `x` and `x ± δ`. -/
theorem abs_sub_le_of_near_parabola (hf : ConvexOn ℝ S f) (hx : x ∈ interior S) (hδ : 0 < δ)
    (hl : x - δ ∈ S) (hr : x + δ ∈ S)
    (hε : ∀ q ∈ ({x - δ, x, x + δ} : Set ℝ), |f q - c * (q * (q - 1))| ≤ ε) {t : ℝ}
    (ht : t ∈ Icc (derivWithin f (Iio x) x) (derivWithin f (Ioi x) x)) :
    |t - c * (2 * x - 1)| ≤ c * δ + 2 * ε / δ := by
  have h1 := ht.2.trans (hf.rightDeriv_le_slope_of_mem_interior hx hr (lt_add_of_pos_right x hδ))
  have h2 := (hf.slope_le_leftDeriv_of_mem_interior hl hx (sub_lt_self x hδ)).trans ht.1
  rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
  rw [slope_def_field, div_le_iff₀ (by linarith)] at h2
  have e0 := abs_le.1 (hε (x - δ) (by simp))
  have e1 := abs_le.1 (hε x (by simp))
  have e2 := abs_le.1 (hε (x + δ) (by simp))
  rw [show c * δ + 2 * ε / δ = (c * δ ^ 2 + 2 * ε) / δ by field_simp, le_div_iff₀ hδ,
    ← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, abs_le]
  constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2]

/-- The mass of `f''` on `[r, s]` is within `2 (c δ + 2ε/δ)` of `2c (s - r)`. -/
theorem abs_mass_sub_le_of_near_parabola (hf : ConvexOn ℝ S f) (hδ : 0 < δ) {r s : ℝ}
    (hrS : r ∈ interior S) (hsS : s ∈ interior S) (hrl : r - δ ∈ S) (hrr : r + δ ∈ S)
    (hsl : s - δ ∈ S) (hsr : s + δ ∈ S) (hε : ∀ q ∈ S, |f q - c * (q * (q - 1))| ≤ ε) :
    |derivWithin f (Ioi s) s - derivWithin f (Iio r) r - 2 * c * (s - r)| ≤
      2 * (c * δ + 2 * ε / δ) := by
  have key {x : ℝ} (hx : x ∈ interior S) (hl : x - δ ∈ S) (hr : x + δ ∈ S) {t : ℝ} :=
    abs_sub_le_of_near_parabola (c := c) (ε := ε) (t := t) hf hx hδ hl hr (by
      rintro q (rfl | rfl | rfl)
      exacts [hε _ hl, hε _ (interior_subset hx), hε _ hr])
  have h1 := abs_le.1 (key hsS hsl hsr
    ⟨hf.leftDeriv_le_rightDeriv_of_mem_interior hsS, le_rfl⟩)
  have h2 := abs_le.1 (key hrS hrl hrr
    ⟨le_rfl, hf.leftDeriv_le_rightDeriv_of_mem_interior hrS⟩)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end ScalarMultifractal.Convex.Stieltjes
