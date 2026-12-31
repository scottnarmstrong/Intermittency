module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Young-type inequalities for moments in `[0, ∞]`

Elementary tools for the Stratonovich difference of Kunita's sums (`sections/07-pf-composition.tex:3`): the
weighted Young inequality `x y ≤ σ x² + σ⁻¹ y²`, the resulting bound of `∫⁻ f g` by two second moments, and
the lowering of a moment exponent at scale `s`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MatrixChaos

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Weighted Young inequality in `[0, ∞]`. -/
theorem strat_mul_le_young (x y : ℝ≥0∞) {σ : ℝ} (hσ : 0 < σ) :
    x * y ≤ ENNReal.ofReal σ * x ^ 2 + ENNReal.ofReal σ⁻¹ * y ^ 2 := by
  have hσ' : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.2 hσ).ne'
  have hσ'' : ENNReal.ofReal σ⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hσ)).ne'
  by_cases hx : x = ⊤
  · by_cases hy : y = 0
    · simp [hy]
    · simp [hx, hσ', hy]
  by_cases hy : y = ⊤
  · by_cases hx0 : x = 0
    · simp [hx0, hy, hσ'']
    · simp [hy, hσ'', hx0]
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := y), ← ENNReal.ofReal_pow
    x.coe_nonneg, ← ENNReal.ofReal_pow y.coe_nonneg, ← ENNReal.ofReal_mul x.coe_nonneg,
    ← ENNReal.ofReal_mul hσ.le, ← ENNReal.ofReal_mul (inv_pos.2 hσ).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := mul_nonneg (inv_pos.2 hσ).le (sq_nonneg (σ * (x : ℝ) - y))
  have e : σ⁻¹ * (σ * (x : ℝ) - y) ^ 2 = σ * x ^ 2 - 2 * (x * y) + σ⁻¹ * y ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg x.coe_nonneg y.coe_nonneg]

/-- `∫⁻ f g` from the second moments of `f` and `g`. -/
theorem strat_lintegral_mul_le {f g : Ω → ℝ≥0∞} (hf : Measurable f) {σ α β : ℝ} (hσ : 0 < σ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hfα : ∫⁻ ω, f ω ^ 2 ∂P ≤ ENNReal.ofReal α)
    (hgβ : ∫⁻ ω, g ω ^ 2 ∂P ≤ ENNReal.ofReal β) :
    ∫⁻ ω, f ω * g ω ∂P ≤ ENNReal.ofReal (σ * α + σ⁻¹ * β) := by
  calc ∫⁻ ω, f ω * g ω ∂P ≤ ∫⁻ ω, (ENNReal.ofReal σ * f ω ^ 2 + ENNReal.ofReal σ⁻¹ * g ω ^ 2) ∂P :=
        lintegral_mono fun ω => strat_mul_le_young _ _ hσ
    _ = ENNReal.ofReal σ * ∫⁻ ω, f ω ^ 2 ∂P + ENNReal.ofReal σ⁻¹ * ∫⁻ ω, g ω ^ 2 ∂P := by
        rw [lintegral_add_left ((hf.pow_const 2).const_mul _), lintegral_const_mul' _ _
          ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal σ * ENNReal.ofReal α + ENNReal.ofReal σ⁻¹ * ENNReal.ofReal β := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hσ.le, ← ENNReal.ofReal_mul (inv_pos.2 hσ).le,
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg (inv_pos.2 hσ).le hβ)]

/-- Lowering a moment exponent at scale `s`: `∫⁻ Θ^p ≤ s^p (1 + C)` if `∫⁻ Θ^q ≤ C s^q`. -/
theorem strat_lintegral_pow_le [IsProbabilityMeasure P] {Θ : Ω → ℝ≥0∞} {p q : ℕ} (hpq : p ≤ q) {s C : ℝ} (hs : 0 < s)
    (hC : 0 ≤ C) (h : ∫⁻ ω, Θ ω ^ q ∂P ≤ ENNReal.ofReal (C * s ^ q)) :
    ∫⁻ ω, Θ ω ^ p ∂P ≤ ENNReal.ofReal ((1 + C) * s ^ p) := by
  have key : ∀ x : ℝ≥0∞, x ^ p ≤ ENNReal.ofReal (s ^ p) +
      ENNReal.ofReal (s ^ p / s ^ q) * x ^ q := fun x => by
    by_cases hx : x = ⊤
    · have : ENNReal.ofReal (s ^ p / s ^ q) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
      rcases Nat.eq_zero_or_pos q with hq | hq
      · have : p = 0 := by omega
        subst this; subst hq; simp
      · simp [hx, this, hq.ne']
    lift x to ℝ≥0 using hx
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow x.coe_nonneg,
      ← ENNReal.ofReal_pow x.coe_nonneg, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set t : ℝ := (x : ℝ) with htx
    have ht : 0 ≤ t := x.coe_nonneg
    have hu : (t / s) ^ p ≤ 1 + (t / s) ^ q := by
      rcases le_total (t / s) 1 with h1 | h1
      · exact (pow_le_one₀ (by positivity) h1).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ h1 hpq).trans (le_add_of_nonneg_left zero_le_one)
    have := mul_le_mul_of_nonneg_left hu (pow_nonneg hs.le p)
    calc t ^ p = s ^ p * (t / s) ^ p := by rw [div_pow]; field_simp
      _ ≤ _ := this
      _ = _ := by rw [mul_add, mul_one, div_pow]; field_simp
  calc ∫⁻ ω, Θ ω ^ p ∂P ≤ ∫⁻ ω, (ENNReal.ofReal (s ^ p) +
        ENNReal.ofReal (s ^ p / s ^ q) * Θ ω ^ q) ∂P := lintegral_mono fun ω => key _
    _ = ENNReal.ofReal (s ^ p) + ENNReal.ofReal (s ^ p / s ^ q) * ∫⁻ ω, Θ ω ^ q ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (s ^ p) + ENNReal.ofReal (s ^ p / s ^ q) * ENNReal.ofReal (C * s ^ q) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        field_simp

end MatrixChaos
