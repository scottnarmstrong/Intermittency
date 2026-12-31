module

public import SpontaneousStochasticity.Brown.Clock
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Exponential moment and upper tail of the random observation time -/

public section

namespace SpontaneousStochasticity.Gauss

open Brown MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal

private theorem gaussian_one_clock_exponential (rate : Set.Ioi (0 : ℝ)) (a : ℝ)
    (ha : a < rate.1) :
    (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (a * (s : ℝ))) ∂exponentialClock rate) =
      ENNReal.ofReal (rate.1 / (rate.1 - a)) := by
  let lam := rate.1
  have hm : Measurable (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (a * (s : ℝ)))) := by
    fun_prop
  rw [lintegral_exponentialClock rate hm, div_eq_mul_inv, ENNReal.ofReal_mul rate.property.le]
  congr 1
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam - a) * t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [Real.coe_toNNReal t (le_of_lt ht), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    _ = laplaceWeight (lam - a) univ := by
      rw [← lintegral_one, lintegral_laplaceWeight _ measurable_const]
      simp only [mul_one]
    _ = _ := laplaceWeight_univ (sub_pos.mpr ha)

theorem gaussian_clock_exponential_moment (rate : Set.Ioi (0 : ℝ)) (a : ℝ)
    (ha : a < rate.1) (k : ℕ) :
    (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (a * (s : ℝ))) ∂exponentialClockSum rate k) =
      ENNReal.ofReal ((rate.1 / (rate.1 - a)) ^ k) := by
  let f (s : ℝ≥0) := ENNReal.ofReal (Real.exp (a * (s : ℝ)))
  have hf : Measurable f := by dsimp only [f]; fun_prop
  induction k with
  | zero =>
    simp [exponentialClockSum]
  | succ k ih =>
    have hAdd : Measurable (fun p : ℝ≥0 × ℝ≥0 => p.1 + p.2) := measurable_fst.add measurable_snd
    change (∫⁻ s, f s ∂exponentialClockSum rate (k + 1)) = _
    rw [exponentialClockSum, lintegral_map hf hAdd]
    have hmul (p : ℝ≥0 × ℝ≥0) : f (p.1 + p.2) = f p.1 * f p.2 := by
      dsimp only [f, NNReal.coe_add]
      rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    simp_rw [hmul]
    let := exponentialClock_isProbabilityMeasure rate
    let := exponentialClockSum_isProbabilityMeasure rate k
    rw [lintegral_prod_mul hf.aemeasurable hf.aemeasurable, ih,
      gaussian_one_clock_exponential rate a ha, ← ENNReal.ofReal_mul (div_nonneg rate.property.le (sub_pos.mpr ha).le),
      pow_succ']

/-- The probability that the Erlang clock exceeds twice its mean.
This is the second estimate of sections/09-fixed-time.tex:127–129. -/
theorem gaussian_clock_measure_gt_twice_mean (rate : Set.Ioi (0 : ℝ)) (k : ℕ)
    (t : ℝ≥0) (hmean : rate.1 * (t : ℝ) = k) :
    exponentialClockSum rate k {s | 2 * t < s} ≤ ENNReal.ofReal ((2 / Real.exp 1) ^ k) := by
  let a := rate.1 / 2
  have ha : 0 < a := half_pos rate.property
  have ha' : a < rate.1 := half_lt_self rate.property
  let f (s : ℝ≥0) := ENNReal.ofReal (Real.exp (a * (s : ℝ)))
  have hf : Measurable f := by dsimp only [f]; fun_prop
  let b := ENNReal.ofReal (Real.exp (k : ℝ))
  have hsub : {s : ℝ≥0 | 2 * t < s} ⊆ {s | b ≤ f s} := by
    intro s hs
    have hs' : 2 * (t : ℝ) ≤ s := by
      change 2 * t < s at hs
      exact_mod_cast hs.le
    have he : a * (2 * (t : ℝ)) = k := by dsimp only [a]; linarith only [hmean]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (he ▸ mul_le_mul_of_nonneg_left hs' ha.le))
  refine (measure_mono hsub).trans <|
    (meas_ge_le_lintegral_div hf.aemeasurable ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      ENNReal.ofReal_ne_top).trans_eq ?_
  have hRate : rate.1 / (rate.1 - a) = 2 := by
    apply (div_eq_iff (sub_pos.mpr ha').ne').2
    dsimp only [a]
    ring
  dsimp only [f, b]
  rw [gaussian_clock_exponential_moment rate a ha', hRate,
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), div_pow, ← Real.exp_nat_mul, mul_one]

end SpontaneousStochasticity.Gauss
