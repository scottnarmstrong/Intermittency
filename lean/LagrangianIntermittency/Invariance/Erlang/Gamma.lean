module

public import SpontaneousStochasticity.Gauss.ClockMoments

/-! # The Gamma clock: mean, variance and Chebyshev bounds

`sections/10-clt.tex:77–81` (`e.clt.gamma`) and `12:72, 12:76–78`: the Erlang clock sum of `k` exponential
clocks of rate `k/T` has mean `T` and variance `T²/k`, hence `ℙ[|Γ − T| > k^{−2/5} T] ≤ k^{−1/5}` and
`ℙ[Γ > 2T] ≤ 1/k` (the paper's `Γ`
is the clock divided by `T = sτ`). -/

public section

open MeasureTheory SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Invariance

/-- Mean and variance of the Gamma clock: if `rate · T = k ≥ 1` then
`∫ (s − T)² = T²/k`, and `s ↦ (s − T)²` is integrable. -/
theorem llerl_gamma_variance (rate : Set.Ioi (0 : ℝ)) {k : ℕ} (hk : 1 ≤ k) {T : ℝ}
    (hmean : rate.1 * T = k) :
    Integrable (fun s : ℝ≥0 ↦ ((s : ℝ) - T) ^ 2) (Brown.exponentialClockSum rate k) ∧
      ∫ s : ℝ≥0, ((s : ℝ) - T) ^ 2 ∂Brown.exponentialClockSum rate k = T ^ 2 / k := by
  have := Brown.exponentialClockSum_isProbabilityMeasure rate k
  obtain ⟨h1, h2, e1, e2⟩ := Gauss.gaussian_clock_raw_moments rate k
  have hr := rate.2.ne'
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hT : T = k / rate.1 := by field_simp; linarith
  have hexp : (fun s : ℝ≥0 ↦ ((s : ℝ) - T) ^ 2) =
      fun s : ℝ≥0 ↦ (s : ℝ) ^ 2 - 2 * T * (s : ℝ) + T ^ 2 := by funext s; ring
  have hint : Integrable (fun s : ℝ≥0 ↦ ((s : ℝ) - T) ^ 2) (Brown.exponentialClockSum rate k) := by
    rw [hexp]
    exact (h2.sub (h1.const_mul _)).add (integrable_const _)
  refine ⟨hint, ?_⟩
  have h3 : Integrable (fun s : ℝ≥0 ↦ (s : ℝ) ^ 2 - 2 * T * (s : ℝ))
      (Brown.exponentialClockSum rate k) := h2.sub (h1.const_mul _)
  rw [hexp, integral_add h3 (integrable_const _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, e1, e2]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hT]
  field_simp
  ring

/-- Chebyshev for the Gamma clock: if `rate · T = k ≥ 1` and `a > 0`, the clock sum deviates from
its mean `T` by more than `a` with probability at most `T²/(k a²)`. -/
theorem llerl_gamma_chebyshev (rate : Set.Ioi (0 : ℝ)) {k : ℕ} (hk : 1 ≤ k) {T : ℝ}
    (hmean : rate.1 * T = k) {a : ℝ} (ha : 0 < a) :
    Brown.exponentialClockSum rate k {s : ℝ≥0 | a < |(s : ℝ) - T|} ≤
      ENNReal.ofReal (T ^ 2 / k / a ^ 2) := by
  obtain ⟨hint, hval⟩ := llerl_gamma_variance rate hk hmean
  have hsub : {s : ℝ≥0 | a < |(s : ℝ) - T|} ⊆
      {s | ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (((s : ℝ) - T) ^ 2)} := by
    intro s hs
    have h : a ^ 2 ≤ |(s : ℝ) - T| ^ 2 := pow_le_pow_left₀ ha.le (le_of_lt hs) 2
    exact ENNReal.ofReal_le_ofReal (by rwa [sq_abs] at h)
  have hf : Measurable fun s : ℝ≥0 ↦ ENNReal.ofReal (((s : ℝ) - T) ^ 2) := by fun_prop
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hf.aemeasurable
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun s ↦ sq_nonneg _),
    hval, ENNReal.ofReal_div_of_pos (show (0 : ℝ) < a ^ 2 by positivity)]

/-- **Gamma clock, Chebyshev** (`e.clt.gamma`, 10:79): for `k ≥ 1` and `rate · T = k`,
`ℙ[|Γ − T| > k^{−2/5} T] ≤ k^{−1/5}` for the clock sum `Γ` of `k` exponential clocks of rate `k/T`. -/
theorem llerl_gamma_tail (rate : Set.Ioi (0 : ℝ)) {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T)
    (hmean : rate.1 * T = k) :
    Brown.exponentialClockSum rate k
        {s : ℝ≥0 | (k : ℝ) ^ (-(2 / 5 : ℝ)) * T < |(s : ℝ) - T|} ≤
      ENNReal.ofReal ((k : ℝ) ^ (-(1 / 5 : ℝ))) := by
  have hk0 : (0 : ℝ) < k := by positivity
  refine (llerl_gamma_chebyshev rate hk hmean (by positivity)).trans_eq ?_
  congr 1
  have : ((k : ℝ) ^ (-(2 / 5 : ℝ))) ^ 2 = (k : ℝ) ^ (-(4 / 5 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
    norm_num
  rw [mul_pow, this, show (-(1 / 5 : ℝ)) = -1 - (-(4 / 5 : ℝ)) by norm_num, Real.rpow_sub hk0,
    Real.rpow_neg_one]
  field_simp

/-- **Gamma clock, upper tail** (`12:76`, `10:79`): `ℙ[Γ > 2T] ≤ 1/k` for `rate · T = k ≥ 1`. -/
theorem llerl_gamma_gt_two (rate : Set.Ioi (0 : ℝ)) {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T)
    (hmean : rate.1 * T = k) :
    Brown.exponentialClockSum rate k {s : ℝ≥0 | 2 * T < (s : ℝ)} ≤ ENNReal.ofReal (1 / k) := by
  refine (measure_mono fun s hs ↦ ?_).trans
    ((llerl_gamma_chebyshev rate hk hmean hT).trans_eq ?_)
  · change T < |(s : ℝ) - T|
    exact lt_of_lt_of_le (by linarith [show 2 * T < (s : ℝ) from hs]) (le_abs_self _)
  · congr 1
    field_simp

end LagrangianIntermittency.Invariance
