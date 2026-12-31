module

public import MatrixChaos.Composition.BackInv.Step.Taylor
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # The one-step error as a function of the increment field

`stepErr β f z = β (f z - f (z + β f z))` is the one-step error of the forward Euler step after
the backward Euler step for the increment field `f` and `β = g(t_j)^{1/2}`. From a weighted bound
`‖Df y‖ ≤ Θ (1 + ‖y - z‖)²` on the field and `|β| ≤ B`:
`∫⁻ ‖stepErr‖^n ≤ K (∫⁻ ‖f z‖^{2n} + ∫⁻ ‖f z‖^{6n}) + ∫⁻ Θ^{2n}`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The one-step error `β (f z - f (z + β f z))`. -/
@[expose] noncomputable def stepErr (β : ℝ) (f : E → E) (z : E) : E :=
  β • (f z - f (z + β • f z))

private theorem add_pow_le_two_pow_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    (x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m) := by
  have h : x + y ≤ 2 * max x y := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (x + y) ^ m ≤ (2 * max x y) ^ m := by gcongr
    _ = 2 ^ m * max x y ^ m := mul_pow _ _ _
    _ ≤ _ := by
      gcongr
      rcases le_total x y with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg hx m]
      · rw [max_eq_left h]; linarith [pow_nonneg hy m]

private theorem poly_first {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (n : ℕ) :
    (B * (r * (1 + r) ^ 2)) ^ (2 * n) ≤ 16 ^ n * B ^ (2 * n) * (r ^ (2 * n) + r ^ (6 * n)) := by
  have h1 : r * (1 + r) ^ 2 ≤ 2 * (r + r ^ 3) := by nlinarith [mul_nonneg hr (sq_nonneg (1 - r))]
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  calc (B * (r * (1 + r) ^ 2)) ^ (2 * n) ≤ (B * (2 * (r + r ^ 3))) ^ (2 * n) := by gcongr
    _ = 4 ^ n * B ^ (2 * n) * (r + r ^ 3) ^ (2 * n) := by rw [mul_pow, mul_pow, h4]; ring
    _ ≤ 4 ^ n * B ^ (2 * n) * (4 ^ n * (r ^ (2 * n) + r ^ (6 * n))) := by
        gcongr
        have := add_pow_le_two_pow_mul hr (pow_nonneg hr 3) (2 * n)
        rwa [h4, ← pow_mul, show 3 * (2 * n) = 6 * n by ring] at this
    _ = _ := by rw [show (16 : ℝ) ^ n = 4 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]; ring

private theorem enn_mul_pow_le (x y : ℝ≥0∞) (n : ℕ) : (x * y) ^ n ≤ x ^ (2 * n) + y ^ (2 * n) := by
  rcases le_total x y with h | h
  · calc (x * y) ^ n ≤ (y * y) ^ n := by gcongr
      _ = y ^ (2 * n) := by rw [← pow_two, ← pow_mul]
      _ ≤ _ := le_add_self
  · calc (x * y) ^ n ≤ (x * x) ^ n := by gcongr
      _ = x ^ (2 * n) := by rw [← pow_two, ← pow_mul]
      _ ≤ _ := le_self_add

/-- The pointwise bound `‖stepErr‖ ≤ ofReal (B r (1 + r)²) Θ`, `r = B ‖f z‖`. -/
theorem enorm_stepErr_le {f : E → E} (hf : Differentiable ℝ f) {z : E} {β B : ℝ} (hβ : |β| ≤ B)
    {Θ : ℝ≥0∞} (hΘ : ∀ y, ‖fderiv ℝ f y‖ₑ ≤ Θ * ENNReal.ofReal ((1 + ‖y - z‖) ^ 2)) :
    ‖stepErr β f z‖ₑ ≤
      ENNReal.ofReal (B * ((B * ‖f z‖) * (1 + B * ‖f z‖) ^ 2)) * Θ := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hβ
  have h1 := enorm_sub_le_of_weighted hf z (β • f z) hΘ
  have hn : ‖β • f z‖ ≤ B * ‖f z‖ := by
    rw [norm_smul, Real.norm_eq_abs]; gcongr
  calc ‖stepErr β f z‖ₑ = ENNReal.ofReal |β| * ‖f (z + β • f z) - f z‖ₑ := by
        rw [stepErr, enorm_smul, ← enorm_neg (f z - _), neg_sub, Real.enorm_eq_ofReal_abs]
    _ ≤ ENNReal.ofReal |β| * (Θ * ENNReal.ofReal (‖β • f z‖ * (1 + ‖β • f z‖) ^ 2)) := by gcongr
    _ = ENNReal.ofReal (|β| * (‖β • f z‖ * (1 + ‖β • f z‖) ^ 2)) * Θ := by
        rw [ENNReal.ofReal_mul (abs_nonneg _), mul_left_comm, mul_comm Θ]
    _ ≤ _ := by gcongr

/-- The `n`-th moment of the one-step error against a weighted bound on `Df`. -/
theorem lintegral_stepErr_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → E → E}
    (hf : ∀ ω, Differentiable ℝ (f ω)) {z : E} {β B : ℝ} (hβ : |β| ≤ B) {Θ : Ω → ℝ≥0∞}
    (hΘ : ∀ ω y, ‖fderiv ℝ (f ω) y‖ₑ ≤ Θ ω * ENNReal.ofReal ((1 + ‖y - z‖) ^ 2))
    (hfm : Measurable fun ω => ‖f ω z‖ₑ) (n : ℕ) :
    ∫⁻ ω, ‖stepErr β (f ω) z‖ₑ ^ n ∂P ≤
      ENNReal.ofReal (16 ^ n * B ^ (2 * n) * (B ^ (2 * n) + B ^ (6 * n))) *
        (∫⁻ ω, ‖f ω z‖ₑ ^ (2 * n) ∂P + ∫⁻ ω, ‖f ω z‖ₑ ^ (6 * n) ∂P) + ∫⁻ ω, Θ ω ^ (2 * n) ∂P := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hβ
  have hpt : ∀ ω, ‖stepErr β (f ω) z‖ₑ ^ n ≤
      ENNReal.ofReal (16 ^ n * B ^ (2 * n) * (B ^ (2 * n) + B ^ (6 * n))) *
        (‖f ω z‖ₑ ^ (2 * n) + ‖f ω z‖ₑ ^ (6 * n)) + Θ ω ^ (2 * n) := by
    intro ω
    set a := ‖f ω z‖ with ha
    have ha0 : 0 ≤ a := norm_nonneg _
    have h1 := (pow_le_pow_left' (enorm_stepErr_le (hf ω) hβ (hΘ ω)) n).trans (enn_mul_pow_le _ _ n)
    refine h1.trans (add_le_add_left ?_ _)
    rw [← ENNReal.ofReal_pow (by positivity)]
    have hr : 0 ≤ B * a := by positivity
    have := poly_first hB hr n
    calc ENNReal.ofReal ((B * ((B * a) * (1 + B * a) ^ 2)) ^ (2 * n))
        ≤ ENNReal.ofReal (16 ^ n * B ^ (2 * n) * ((B * a) ^ (2 * n) + (B * a) ^ (6 * n))) :=
          ENNReal.ofReal_le_ofReal (by simpa [mul_assoc] using this)
      _ ≤ ENNReal.ofReal (16 ^ n * B ^ (2 * n) * (B ^ (2 * n) + B ^ (6 * n))) *
          (ENNReal.ofReal (a ^ (2 * n)) + ENNReal.ofReal (a ^ (6 * n))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_pow, mul_pow]
          have key : B ^ (2 * n) * a ^ (2 * n) + B ^ (6 * n) * a ^ (6 * n) ≤
              (B ^ (2 * n) + B ^ (6 * n)) * (a ^ (2 * n) + a ^ (6 * n)) := by
            nlinarith [mul_nonneg (pow_nonneg hB (2 * n)) (pow_nonneg ha0 (6 * n)),
              mul_nonneg (pow_nonneg hB (6 * n)) (pow_nonneg ha0 (2 * n))]
          calc _ ≤ 16 ^ n * B ^ (2 * n) * ((B ^ (2 * n) + B ^ (6 * n)) * (a ^ (2 * n) + a ^ (6 * n))) :=
                mul_le_mul_of_nonneg_left key (by positivity)
            _ = _ := by ring
      _ = _ := by simp only [ha, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc ∫⁻ ω, ‖stepErr β (f ω) z‖ₑ ^ n ∂P ≤ ∫⁻ ω, (ENNReal.ofReal (16 ^ n * B ^ (2 * n) *
        (B ^ (2 * n) + B ^ (6 * n))) * (‖f ω z‖ₑ ^ (2 * n) + ‖f ω z‖ₑ ^ (6 * n)) +
        Θ ω ^ (2 * n)) ∂P := lintegral_mono hpt
    _ = _ := by
        have hm : Measurable fun ω => ‖f ω z‖ₑ ^ (2 * n) + ‖f ω z‖ₑ ^ (6 * n) :=
          (hfm.pow_const _).add (hfm.pow_const _)
        rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm,
          lintegral_add_left (hfm.pow_const _)]

private theorem poly_second {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) :
    (B * (r ^ 2 * (1 + r) ^ 2)) ^ 2 ≤ 8 * B ^ 2 * (r ^ 4 + r ^ 8) := by
  have h1 : r ^ 2 * (1 + r) ^ 2 ≤ 2 * (r ^ 2 + r ^ 4) := by
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (1 - r)), sq_nonneg r]
  calc (B * (r ^ 2 * (1 + r) ^ 2)) ^ 2 ≤ (B * (2 * (r ^ 2 + r ^ 4))) ^ 2 := by gcongr
    _ = 4 * B ^ 2 * (r ^ 2 + r ^ 4) ^ 2 := by ring
    _ ≤ 4 * B ^ 2 * (2 * (r ^ 4 + r ^ 8)) := by
        gcongr
        nlinarith [sq_nonneg (r ^ 2 - r ^ 4)]
    _ = _ := by ring

/-- The pointwise bound for the mean-zero part: `stepErr + β² Df(z) f(z) = -β R`, with `R` the
second-order Taylor remainder, `‖R‖ ≤ ‖h‖² (1 + ‖h‖)² Θ`. -/
theorem enorm_stepErr_add_le {f : E → E} (hf : ContDiff ℝ 2 f) {z : E} {β B : ℝ} (hβ : |β| ≤ B)
    {Θ : ℝ≥0∞}
    (hΘ : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ₑ ≤ Θ * ENNReal.ofReal ((1 + ‖y - z‖) ^ 2)) :
    ‖stepErr β f z + β ^ 2 • fderiv ℝ f z (f z)‖ₑ ≤
      ENNReal.ofReal (B * ((B * ‖f z‖) ^ 2 * (1 + B * ‖f z‖) ^ 2)) * Θ := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hβ
  have h1 := enorm_taylor_le_of_weighted hf z (β • f z) hΘ
  have hn : ‖β • f z‖ ≤ B * ‖f z‖ := by
    rw [norm_smul, Real.norm_eq_abs]; gcongr
  have hid : stepErr β f z + β ^ 2 • fderiv ℝ f z (f z) =
      -(β • (f (z + β • f z) - f z - fderiv ℝ f z (β • f z))) := by
    simp only [stepErr, map_smul, smul_sub, smul_smul, neg_sub, pow_two]
    abel
  calc ‖stepErr β f z + β ^ 2 • fderiv ℝ f z (f z)‖ₑ
      = ENNReal.ofReal |β| * ‖f (z + β • f z) - f z - fderiv ℝ f z (β • f z)‖ₑ := by
        rw [hid, enorm_neg, enorm_smul, Real.enorm_eq_ofReal_abs]
    _ ≤ ENNReal.ofReal |β| * (Θ * ENNReal.ofReal (‖β • f z‖ ^ 2 * (1 + ‖β • f z‖) ^ 2)) := by
        gcongr
    _ = ENNReal.ofReal (|β| * (‖β • f z‖ ^ 2 * (1 + ‖β • f z‖) ^ 2)) * Θ := by
        rw [ENNReal.ofReal_mul (abs_nonneg _), mul_left_comm, mul_comm Θ]
    _ ≤ _ := by gcongr

/-- The first moment of the mean-zero part against a weighted bound on `D²f`
(Young's inequality with the free parameter `c`). -/
theorem lintegral_stepErr_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → E → E}
    (hf : ∀ ω, ContDiff ℝ 2 (f ω)) {z : E} {β B : ℝ} (hβ : |β| ≤ B) {Θ : Ω → ℝ≥0∞}
    (hΘ : ∀ ω y, ‖fderiv ℝ (fderiv ℝ (f ω)) y‖ₑ ≤ Θ ω * ENNReal.ofReal ((1 + ‖y - z‖) ^ 2))
    (hfm : Measurable fun ω => ‖f ω z‖ₑ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ ω, ‖stepErr β (f ω) z + β ^ 2 • fderiv ℝ (f ω) z (f ω z)‖ₑ ∂P ≤
      ENNReal.ofReal (c * (8 * B ^ 2 * (B ^ 4 + B ^ 8))) *
        (∫⁻ ω, ‖f ω z‖ₑ ^ 4 ∂P + ∫⁻ ω, ‖f ω z‖ₑ ^ 8 ∂P) +
      (ENNReal.ofReal c)⁻¹ * ∫⁻ ω, Θ ω ^ 2 ∂P := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hβ
  have hc0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have hpt : ∀ ω, ‖stepErr β (f ω) z + β ^ 2 • fderiv ℝ (f ω) z (f ω z)‖ₑ ≤
      ENNReal.ofReal (c * (8 * B ^ 2 * (B ^ 4 + B ^ 8))) * (‖f ω z‖ₑ ^ 4 + ‖f ω z‖ₑ ^ 8) +
        (ENNReal.ofReal c)⁻¹ * Θ ω ^ 2 := by
    intro ω
    set a := ‖f ω z‖ with ha
    have ha0 : 0 ≤ a := norm_nonneg _
    have h1 := (enorm_stepErr_add_le (hf ω) hβ (hΘ ω)).trans
      (enn_mul_le_mul_sq_add (c := ENNReal.ofReal c) hc0 ENNReal.ofReal_ne_top)
    refine h1.trans (add_le_add_left ?_ _)
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hc.le]
    have e : ‖f ω z‖ₑ ^ 4 + ‖f ω z‖ₑ ^ 8 = ENNReal.ofReal (a ^ 4 + a ^ 8) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow ha0,
        ENNReal.ofReal_pow ha0, ha, ofReal_norm]
    rw [e, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := poly_second hB (r := B * a) (by positivity)
    have h3 : (B * a) ^ 4 + (B * a) ^ 8 ≤ (B ^ 4 + B ^ 8) * (a ^ 4 + a ^ 8) := by
      rw [mul_pow, mul_pow]
      nlinarith [mul_nonneg (pow_nonneg hB 4) (pow_nonneg ha0 8),
        mul_nonneg (pow_nonneg hB 8) (pow_nonneg ha0 4)]
    calc c * (B * ((B * a) ^ 2 * (1 + B * a) ^ 2)) ^ 2
        ≤ c * (8 * B ^ 2 * ((B * a) ^ 4 + (B * a) ^ 8)) := by gcongr
      _ ≤ c * (8 * B ^ 2 * ((B ^ 4 + B ^ 8) * (a ^ 4 + a ^ 8))) := by gcongr
      _ = _ := by ring
  have hm : Measurable fun ω => ‖f ω z‖ₑ ^ 4 + ‖f ω z‖ₑ ^ 8 :=
    (hfm.pow_const _).add (hfm.pow_const _)
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (c * (8 * B ^ 2 * (B ^ 4 + B ^ 8))) *
        (‖f ω z‖ₑ ^ 4 + ‖f ω z‖ₑ ^ 8) + (ENNReal.ofReal c)⁻¹ * Θ ω ^ 2) ∂P := lintegral_mono hpt
    _ = _ := by
        rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm,
          lintegral_add_left (hfm.pow_const _), lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc0)]

end MatrixChaos
