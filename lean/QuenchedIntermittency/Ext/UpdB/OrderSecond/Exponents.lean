module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exponents of the truncated moments

`sections/12-order.tex`, Steps 8.1 and 8.3: elementary estimates for a convex even function `Υ` of class `C²`
with `Υ(0) = 0`. The derivative `Υ'` is `deriv Υ` and `𝖣(λ) = λ Υ'(λ) - Υ(λ)`.

* `orderExponent_discarded_le`: `E_d ≤ -τ₀ Λ₀ ε₁ / 2`; the case `r₀ = 1` is the exponent `E_∞`.
* `orderExponent_pair_le`: `E_p ≤ -Δ₀ / 2`.
* `orderExponent_terminal_le`: the exponent of the terminal class is at most `-3 Δ₀ / 4`.
* `orderExponent_exists_parameters`: the choice of `ε₁`, `τ₀`, `τ` and `ε`.
-/

public section

namespace QuenchedIntermittency

variable {Υ : ℝ → ℝ}

private theorem deriv_mono (hc : ConvexOn ℝ Set.univ Υ) (hs : ContDiff ℝ 2 Υ) : Monotone (deriv Υ) :=
  monotoneOn_univ.1 (hc.monotoneOn_deriv fun x _ ↦ (hs.differentiable (by norm_num)).differentiableAt)

private theorem deriv_nonneg_of_even (hc : ConvexOn ℝ Set.univ Υ) (hs : ContDiff ℝ 2 Υ)
    (he : ∀ x, Υ (-x) = Υ x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ deriv Υ x := by
  have h₁ : deriv (fun x ↦ Υ (-x)) 0 = -deriv Υ (-0) := deriv_comp_neg Υ 0
  have h₂ : (fun x ↦ Υ (-x)) = Υ := funext he
  rw [h₂, neg_zero] at h₁
  have h₀ : deriv Υ 0 = 0 := by linarith only [h₁]
  exact h₀.symm.le.trans (deriv_mono hc hs hx)

private theorem sub_le_deriv_mul (hc : ConvexOn ℝ Set.univ Υ) (hs : ContDiff ℝ 2 Υ) {x y : ℝ} (hxy : x ≤ y) :
    Υ y - Υ x ≤ deriv Υ y * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hdiff := hs.differentiable (by norm_num)
  obtain ⟨c, hc', h⟩ := exists_deriv_eq_slope Υ hlt hdiff.continuous.continuousOn hdiff.differentiableOn
  rw [eq_div_iff (sub_pos.2 hlt).ne'] at h
  rw [← h]
  exact mul_le_mul_of_nonneg_right (deriv_mono hc hs hc'.2.le) (sub_nonneg.2 hxy)

/-- A convex even function which vanishes at `0` is nonnegative and nondecreasing on `[0, ∞)`. -/
theorem orderProfile_monotone (hc : ConvexOn ℝ Set.univ Υ) (hs : ContDiff ℝ 2 Υ) (he : ∀ x, Υ (-x) = Υ x)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Υ x ≤ Υ y := by
  have hdiff := hs.differentiable (by norm_num)
  exact monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn hdiff.differentiableOn
    (fun x hx ↦ deriv_nonneg_of_even hc hs he (interior_subset hx)) hx (hx.trans hxy) hxy

/-- The function `𝖣(λ) = λ Υ'(λ) - Υ(λ)` is nondecreasing on `[0, ∞)`. -/
theorem orderProfile_legendre_monotone (hc : ConvexOn ℝ Set.univ Υ) (hs : ContDiff ℝ 2 Υ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : x * deriv Υ x - Υ x ≤ y * deriv Υ y - Υ y := by
  have h₁ := sub_le_deriv_mul hc hs hxy
  have h₂ := mul_le_mul_of_nonneg_left (deriv_mono hc hs hxy) hx
  linarith only [h₁, h₂]

private theorem taylor_le (hs : ContDiff ℝ 2 Υ) {b M₂ : ℝ}
    (hM : ∀ x ∈ Set.Icc 0 b, deriv (deriv Υ) x ≤ M₂) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    Υ y ≤ Υ x + deriv Υ x * (y - x) + M₂ / 2 * (y - x) ^ 2 := by
  have hdiff := hs.differentiable (by norm_num)
  have hdiff' : Differentiable ℝ (deriv Υ) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 (by rw [one_add_one_eq_two]; exact hs)).2.2.differentiable (by norm_num)
  have h₁ {s : ℝ} (hxs : x ≤ s) (hs' : s ≤ y) : deriv Υ s - deriv Υ x ≤ M₂ * (s - x) :=
    (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le hdiff'.continuous.continuousOn hdiff'.differentiableOn
      (fun z hz ↦ by
        have hz := interior_subset hz
        exact hM z ⟨hx.trans hz.1, hz.2.trans hy⟩) x ⟨le_rfl, hxy⟩ s ⟨hxs, hs'⟩ hxs
  let φ (s : ℝ) : ℝ := deriv Υ x * (s - x) + M₂ / 2 * (s - x) ^ 2 - Υ s
  have hφ (s : ℝ) : HasDerivAt φ (deriv Υ x + M₂ * (s - x) - deriv Υ s) s := by
    have h := ((((hasDerivAt_id s).sub_const x).const_mul (deriv Υ x)).add
      ((((hasDerivAt_id s).sub_const x).pow 2).const_mul (M₂ / 2))).sub (hdiff s).hasDerivAt
    refine h.congr_deriv ?_
    simp only [id]
    push_cast
    ring
  have h := monotoneOn_of_deriv_nonneg (convex_Icc x y)
    (fun s _ ↦ (hφ s).continuousAt.continuousWithinAt) (fun s _ ↦ (hφ s).differentiableAt.differentiableWithinAt)
    (fun s hs' ↦ by
      have hs' := interior_subset hs'
      rw [(hφ s).deriv]
      linarith only [h₁ hs'.1 hs'.2]) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  simp only [φ, sub_self] at h
  linarith only [h]

/-- **The exponent of the discarded parts**, `E_d ≤ -τ₀ Λ₀ ε₁ / 2`. The value `r₀ = 1` gives the exponent
`E_∞` of the terminal level. -/
theorem orderExponent_discarded_le (hc : ConvexOn ℝ Set.univ Υ) (hs : ContDiff ℝ 2 Υ)
    (he : ∀ x, Υ (-x) = Υ x) (h0 : Υ 0 = 0) {Λ₀ Λ M₂ ε₁ τ₀ τ ε r₀ x : ℝ} (hΛ₀ : 0 < Λ₀)
    (hM : ∀ x ∈ Set.Icc 0 (2 * Λ), deriv (deriv Υ) x ≤ M₂) (hM₀ : 0 ≤ M₂) (hε₁ : 0 < ε₁)
    (hτ₀ : τ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hτ : τ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hε : 0 ≤ ε)
    (h₁ : M₂ * τ₀ * Λ ≤ ε₁ / 4)
    (h₂ : 3 * τ * Λ * deriv Υ Λ + 9 * M₂ * τ ^ 2 * Λ ^ 2 + 2 * ε * Υ (2 * Λ) ≤ τ₀ * Λ₀ * ε₁ / 4)
    (hr₀ : r₀ ∈ Set.Ioc (0 : ℝ) 1) (hr : 1 / r₀ ≤ 1 + τ) (hx : x ∈ Set.Icc Λ₀ Λ) :
    -τ₀ * x * (deriv Υ x + ε₁) + r₀ * (1 + ε) * Υ ((1 + τ₀) / r₀ * x) - (1 - ε) * Υ x ≤
      -(τ₀ * Λ₀ * ε₁ / 2) := by
  have hx₀ : 0 < x := hΛ₀.trans_le hx.1
  have hΛ : 0 < Λ := hx₀.trans_le hx.2
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (1 + τ₀) / r₀ := ⟨_, rfl⟩
  have hry : r₀ * y = 1 + τ₀ := by rw [hy]; field_simp [hr₀.1.ne']
  have hy₁ : y ≤ 1 + τ₀ + 5 / 4 * τ := by
    have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 + τ₀ by linarith only [hτ₀.1])
    have h' := mul_le_mul_of_nonneg_right hτ₀.2 hτ.1.le
    rw [hy, div_eq_mul_one_div]
    linarith only [h, h']
  have hy₀ : 1 ≤ y := by
    rw [hy, one_le_div hr₀.1]
    linarith only [hr₀.2, hτ₀.1]
  have hrτ : 1 - r₀ ≤ τ := by
    rw [div_le_iff₀ hr₀.1] at hr
    have h := mul_le_mul_of_nonneg_left hr₀.2 hτ.1.le
    linarith only [hr, h]
  have hy₂ : y ≤ 2 := by linarith only [hy₁, hτ₀.2, hτ.2]
  have hxy : x ≤ y * x := le_mul_of_one_le_left hx₀.le hy₀
  have hyb : y * x ≤ 2 * Λ := mul_le_mul hy₂ hx.2 hx₀.le zero_le_two
  have hT := taylor_le hs hM hx₀.le hxy hyb
  have hU₀ : 0 ≤ Υ x := h0.symm.le.trans (orderProfile_monotone hc hs he le_rfl hx₀.le)
  have hD₀ := deriv_nonneg_of_even hc hs he hx₀.le
  have hDmono : x * deriv Υ x ≤ Λ * deriv Υ Λ :=
    mul_le_mul hx.2 (deriv_mono hc hs hx.2) hD₀ hΛ.le
  have hUb : Υ x ≤ Υ (2 * Λ) := orderProfile_monotone hc hs he hx₀.le (hxy.trans hyb)
  have hUy : Υ (y * x) ≤ Υ (2 * Λ) := orderProfile_monotone hc hs he (hx₀.le.trans hxy) hyb
  have hUy₀ : 0 ≤ Υ (y * x) := hU₀.trans (orderProfile_monotone hc hs he hx₀.le hxy)
  -- the first order terms
  have e₁ : r₀ * Υ (y * x) ≤ Υ x + (τ₀ + τ) * (x * deriv Υ x) + M₂ / 2 * ((τ₀ + 5 / 4 * τ) ^ 2 * x ^ 2) := by
    have a₁ : r₀ * Υ x ≤ Υ x := mul_le_of_le_one_left hU₀ hr₀.2
    have a₂ : r₀ * (y - 1) * (x * deriv Υ x) ≤ (τ₀ + τ) * (x * deriv Υ x) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hx₀.le hD₀)
      linarith only [hry, hrτ]
    have a₃ : r₀ * ((y - 1) ^ 2 * x ^ 2) ≤ (τ₀ + 5 / 4 * τ) ^ 2 * x ^ 2 := by
      refine (mul_le_of_le_one_left (by positivity) hr₀.2).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.2 hy₀)
        (by linarith only [hy₁]) 2) (sq_nonneg x)
    have a₄ := mul_le_mul_of_nonneg_left a₃ (show 0 ≤ M₂ / 2 by positivity)
    have a₅ := mul_le_mul_of_nonneg_left hT hr₀.1.le
    linarith only [a₁, a₂, a₄, a₅]
  -- the second order terms
  have e₂ : M₂ / 2 * ((τ₀ + 5 / 4 * τ) ^ 2 * x ^ 2) ≤ τ₀ * x * ε₁ / 4 + 9 * M₂ * τ ^ 2 * Λ ^ 2 := by
    have b₁ : (τ₀ + 5 / 4 * τ) ^ 2 ≤ 2 * τ₀ ^ 2 + 18 * τ ^ 2 := by
      linarith only [sq_nonneg (τ₀ - 5 / 4 * τ), sq_nonneg τ]
    have b₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b₁ (sq_nonneg x))
      (show 0 ≤ M₂ / 2 by positivity)
    have b₃ : M₂ * τ₀ * x * (τ₀ * x) ≤ ε₁ / 4 * (τ₀ * x) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hM₀ hτ₀.1.le)).trans h₁)
        (mul_nonneg hτ₀.1.le hx₀.le)
    have b₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀.le hx.2 2)
      (show 0 ≤ 9 * M₂ * τ ^ 2 by positivity)
    linarith only [b₂, b₃, b₄]
  have e₃ : r₀ * (ε * Υ (y * x)) ≤ ε * Υ (2 * Λ) :=
    (mul_le_of_le_one_left (mul_nonneg hε hUy₀) hr₀.2).trans (mul_le_mul_of_nonneg_left hUy hε)
  have e₄ := mul_le_mul_of_nonneg_left hUb hε
  have e₅ := mul_le_mul_of_nonneg_left hDmono hτ.1.le
  have e₆ : 0 ≤ τ * (Λ * deriv Υ Λ) :=
    mul_nonneg hτ.1.le (mul_nonneg hΛ.le (deriv_nonneg_of_even hc hs he hΛ.le))
  have e₇ : τ₀ * Λ₀ * ε₁ ≤ τ₀ * x * ε₁ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 hτ₀.1.le) hε₁.le
  rw [← hy]
  linarith only [e₁, e₂, e₃, e₄, e₅, e₆, e₇, h₂]

/-- **The exponent of the pairs of one level**, `E_p ≤ -Δ₀ / 2`, where `Δ₀ ≤ d - 𝖣(λ)`. -/
theorem orderExponent_pair_le {D Λ Δ₀ ε₁ τ ε x : ℝ} (hΔ₀ : 0 ≤ Δ₀) (hx : x ∈ Set.Icc 0 Λ)
    (hΔ : Δ₀ ≤ D - (x * deriv Υ x - Υ x)) (hε₁ : 0 ≤ ε₁) (h₁ : Λ * ε₁ ≤ Δ₀ / 8)
    (h₂ : (1 + ε) * Υ ((1 + τ) * x) - Υ x + 2 * ε * Υ x ≤ Δ₀ / 4) :
    -D + x * (deriv Υ x + ε₁) + (1 + ε) * Υ ((1 + τ) * x) - 2 * (1 - ε) * Υ x ≤ -(Δ₀ / 2) := by
  have h := mul_le_mul_of_nonneg_right hx.2 hε₁
  linarith only [hΔ, h₁, h₂, h, hΔ₀]

/-- **The exponent of the terminal class**, at most `-3 Δ₀ / 4`. -/
theorem orderExponent_terminal_le (hc : ConvexOn ℝ Set.univ Υ) (hs : ContDiff ℝ 2 Υ)
    (he : ∀ x, Υ (-x) = Υ x) (h0 : Υ 0 = 0) {D Λ Δ₀ ε₁ τ ε x : ℝ} (hx : x ∈ Set.Icc 0 Λ)
    (hΔ : Δ₀ ≤ D - (x * deriv Υ x - Υ x)) (hε₁ : 0 ≤ ε₁) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (h₁ : Λ * ε₁ ≤ Δ₀ / 8) (h₂ : (1 + ε) * Υ ((1 + τ) * x) - Υ x + 2 * ε * Υ x ≤ Δ₀ / 4) :
    -D + x * (deriv Υ x + ε₁) - (1 - ε) * Υ x ≤ -(3 * Δ₀ / 4) := by
  have h := mul_le_mul_of_nonneg_right hx.2 hε₁
  have h₃ : Υ x ≤ Υ ((1 + τ) * x) :=
    orderProfile_monotone hc hs he hx.1 (le_mul_of_one_le_left hx.1 (by linarith only [hτ]))
  have h₄ : 0 ≤ ε * Υ ((1 + τ) * x) :=
    mul_nonneg hε ((h0.symm.le.trans (orderProfile_monotone hc hs he le_rfl hx.1)).trans h₃)
  linarith only [hΔ, h₁, h₂, h, h₃, h₄]

/-- **The choice of the parameters** `ε₁`, `τ₀`, `τ`, `ε` of Step 8.1 in case (b), for `0 < Λ₀ ≤ Λ` and
`Δ₀ > 0`; `M₂` bounds the second derivative on `[0, 2 Λ]`. -/
theorem orderExponent_exists_parameters (hc : ConvexOn ℝ Set.univ Υ) (hs : ContDiff ℝ 2 Υ)
    (he : ∀ x, Υ (-x) = Υ x) (h0 : Υ 0 = 0) {Λ₀ Λ Δ₀ : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hΔ₀ : 0 < Δ₀) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ (∀ x ∈ Set.Icc 0 (2 * Λ), deriv (deriv Υ) x ≤ M₂) ∧
    ∃ ε₁ > 0, Λ * ε₁ ≤ Δ₀ / 8 ∧
    ∃ τ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4), M₂ * τ₀ * Λ ≤ ε₁ / 4 ∧
    ∃ τ ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ ε ∈ Set.Ioc (0 : ℝ) (1 / 4),
      3 * τ * Λ * deriv Υ Λ + 9 * M₂ * τ ^ 2 * Λ ^ 2 + 2 * ε * Υ (2 * Λ) ≤ τ₀ * Λ₀ * ε₁ / 4 ∧
      ∀ x ∈ Set.Icc Λ₀ Λ, (1 + ε) * Υ ((1 + τ) * x) - Υ x + 2 * ε * Υ x ≤ Δ₀ / 4 := by
  have hΛp : 0 < Λ := hΛ₀.trans_le hΛ
  have hcont : Continuous (deriv (deriv Υ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 (by rw [one_add_one_eq_two]; exact hs)).2.2.continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Λ)).bddAbove_image hcont.continuousOn
  obtain ⟨M₂, hM₂⟩ : ∃ M₂ : ℝ, M₂ = max M 0 := ⟨_, rfl⟩
  have hM₀ : 0 ≤ M₂ := hM₂ ▸ le_max_right ..
  refine ⟨M₂, hM₀, fun x hx ↦ (hM (Set.mem_image_of_mem _ hx)).trans (hM₂ ▸ le_max_left ..),
    Δ₀ / (8 * Λ), by positivity, le_of_eq (by field_simp), ?_⟩
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = Δ₀ / (8 * Λ) := ⟨_, rfl⟩
  have hε₁₀ : 0 < ε₁ := by rw [hε₁]; positivity
  rw [← hε₁]
  -- a small positive number whose product with a given constant is small
  have small {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : ∃ t ∈ Set.Ioc (0 : ℝ) (1 / 4), t * a ≤ b := by
    refine ⟨min (1 / 4) (b / (a + 1)), ⟨by positivity, min_le_left ..⟩, ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right ..) ha).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only) hb.le
  obtain ⟨τ₀, hτ₀, hτ₀'⟩ := small (mul_nonneg hM₀ hΛp.le) (show 0 < ε₁ / 4 by positivity)
  refine ⟨τ₀, hτ₀, by linarith only [hτ₀'], ?_⟩
  have hD₀ {x : ℝ} (hx : 0 ≤ x) := deriv_nonneg_of_even hc hs he hx
  have hU₀ {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Υ x := h0.symm.le.trans (orderProfile_monotone hc hs he le_rfl hx)
  have hθ : 0 < min (τ₀ * Λ₀ * ε₁ / 8) (Δ₀ / 8) :=
    lt_min (by have := hτ₀.1; positivity) (by positivity)
  have hΛ2 : 0 ≤ 2 * Λ := by positivity
  obtain ⟨τ, hτ, hτ'⟩ := small (a := 3 * Λ * deriv Υ Λ + 9 * M₂ * Λ ^ 2 + deriv Υ (2 * Λ) * Λ)
    (by have := hD₀ hΛp.le; have := hD₀ hΛ2; positivity) hθ
  obtain ⟨ε, hε, hε'⟩ := small (a := 3 * Υ (2 * Λ)) (by have := hU₀ hΛ2; positivity) hθ
  have hD₁ := mul_nonneg hτ.1.le (mul_nonneg hΛp.le (hD₀ hΛp.le))
  have hD₂ := mul_nonneg hτ.1.le (mul_nonneg (hD₀ hΛ2) hΛp.le)
  have hD₃ : 0 ≤ τ * (M₂ * Λ ^ 2) := mul_nonneg hτ.1.le (by positivity)
  have hτ₂ : τ ^ 2 * (M₂ * Λ ^ 2) ≤ τ * (M₂ * Λ ^ 2) :=
    mul_le_mul_of_nonneg_right (by rw [pow_two]; exact mul_le_of_le_one_left hτ.1.le (by linarith only [hτ.2]))
      (by positivity)
  have hεU := mul_nonneg hε.1.le (hU₀ hΛ2)
  refine ⟨τ, hτ, ε, hε, ?_, fun x hx ↦ ?_⟩
  · have h₁ := hτ'.trans (min_le_left ..)
    have h₂ := hε'.trans (min_le_left ..)
    linarith only [h₁, h₂, hτ₂, hD₂, hεU]
  · have hx₀ : 0 < x := hΛ₀.trans_le hx.1
    have h₁ := hτ'.trans (min_le_right ..)
    have h₂ := hε'.trans (min_le_right ..)
    have hxy : x ≤ (1 + τ) * x := le_mul_of_one_le_left hx₀.le (by linarith only [hτ.1])
    have hyb : (1 + τ) * x ≤ 2 * Λ := mul_le_mul (by linarith only [hτ.2]) hx.2 hx₀.le zero_le_two
    have h₃ : Υ ((1 + τ) * x) - Υ x ≤ τ * (deriv Υ (2 * Λ) * Λ) := by
      refine (sub_le_deriv_mul hc hs hxy).trans ?_
      calc deriv Υ ((1 + τ) * x) * ((1 + τ) * x - x) ≤ deriv Υ (2 * Λ) * (τ * Λ) := by
            refine mul_le_mul (deriv_mono hc hs hyb) ?_ (sub_nonneg.2 hxy) (hD₀ hΛ2)
            have := mul_le_mul_of_nonneg_left hx.2 hτ.1.le
            linarith only [this]
        _ = _ := by ring
    have h₄ := mul_le_mul_of_nonneg_left (orderProfile_monotone hc hs he (hx₀.le.trans hxy) hyb) hε.1.le
    have h₅ := mul_le_mul_of_nonneg_left (orderProfile_monotone hc hs he hx₀.le (hxy.trans hyb)) hε.1.le
    linarith only [h₁, h₂, h₃, h₄, h₅, hD₁, hD₃]

end QuenchedIntermittency
