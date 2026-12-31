module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Exponential and logarithmic bounds for a symmetric shell observable. -/

public section

open MeasureTheory ProbabilityTheory

namespace AZCondensed.Fresh.Shell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {b : ℝ}

private theorem even_moment_bound
    (hm : ∀ q : ℝ, 1 ≤ q → Integrable (fun ω ↦ |X ω| ^ q) μ ∧
      (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ b * Real.sqrt q)
    (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ (2 * n)) μ ∧
      (∫ ω, X ω ^ (2 * n) ∂μ) ≤ (2 * b ^ 2) ^ n * (n : ℝ) ^ n := by
  by_cases hn : n = 0
  · subst n
    simp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hq : 1 ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * n by omega)
  obtain ⟨hi, h⟩ := hm ((2 * n : ℕ) : ℝ) hq
  have he (ω : Ω) : |X ω| ^ ((2 * n : ℕ) : ℝ) = X ω ^ (2 * n) := by
    simp only [Real.rpow_natCast, pow_mul, sq_abs]
  simp_rw [he] at hi h
  refine ⟨hi, ?_⟩
  have hI : 0 ≤ ∫ ω, X ω ^ (2 * n) ∂μ := integral_nonneg fun ω ↦ by
    rw [pow_mul]
    positivity
  have hbq : 0 ≤ b * Real.sqrt ((2 * n : ℕ) : ℝ) := (Real.rpow_nonneg hI _).trans h
  rw [one_div, Real.rpow_inv_le_iff_of_pos hI hbq (by positivity),
    Real.rpow_natCast, pow_mul, mul_pow, Real.sq_sqrt (by positivity)] at h
  push_cast at h
  convert h using 1
  rw [← mul_pow]
  congr 1
  ring

private theorem cosh_coeff_le
    (hm : ∀ q : ℝ, 1 ≤ q → Integrable (fun ω ↦ |X ω| ^ q) μ ∧
      (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ b * Real.sqrt q) (n : ℕ) :
    (∫ ω, X ω ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) ∂μ) ≤
      (2 * b ^ 2) ^ n / (n.factorial : ℝ) := by
  rw [integral_div]
  refine (div_le_div_of_nonneg_right (even_moment_bound hm n).2 (by positivity)).trans ?_
  have hfac : (n.factorial : ℝ) * (n : ℝ) ^ n ≤ (Nat.factorial (2 * n) : ℝ) := by
    exact_mod_cast (show n.factorial * n ^ n ≤ (2 * n).factorial by
      simpa [show 2 * n - n = n by omega] using
        Nat.factorial_mul_pow_sub_le_factorial (n := n) (m := 2 * n) (by omega))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ = (2 * b ^ 2) ^ n * ((n.factorial : ℝ) * (n : ℝ) ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfac (by positivity)

private theorem cosh_integral_series
    (hX : AEMeasurable X μ)
    (hm : ∀ q : ℝ, 1 ≤ q → Integrable (fun ω ↦ |X ω| ^ q) μ ∧
      (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ b * Real.sqrt q) :
    Integrable (fun ω ↦ Real.cosh (X ω)) μ ∧
      (∫ ω, Real.cosh (X ω) ∂μ) ≤
        Real.exp (2 * b ^ 2) - 2 * b ^ 2 + (∫ ω, X ω ^ 2 ∂μ) / 2 := by
  let F (n : ℕ) (ω : Ω) := X ω ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)
  let A (n : ℕ) := (2 * b ^ 2) ^ n / (n.factorial : ℝ)
  have hF (n : ℕ) : Integrable (F n) μ := (even_moment_bound hm n).1.div_const _
  have hnF (n : ℕ) (ω : Ω) : 0 ≤ F n ω := by
    dsimp [F]
    rw [pow_mul]
    positivity
  have hA (n : ℕ) : (∫ ω, F n ω ∂μ) ≤ A n := cosh_coeff_le hm n
  have hAs : Summable A := Real.summable_pow_div_factorial _
  have hFs : Summable (fun n ↦ ∫ ω, F n ω ∂μ) :=
    hAs.of_nonneg_of_le (fun n ↦ integral_nonneg (hnF n)) hA
  have hL : (∫⁻ ω, ENNReal.ofReal (Real.cosh (X ω)) ∂μ) =
      ∑' n, ENNReal.ofReal (∫ ω, F n ω ∂μ) := by
    calc
      _ = ∫⁻ ω, ∑' n, ENNReal.ofReal (F n ω) ∂μ := by
        congr 1
        funext ω
        rw [Real.cosh_eq_tsum, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hnF n ω)
          (Real.hasSum_cosh (X ω)).summable]
      _ = ∑' n, ∫⁻ ω, ENNReal.ofReal (F n ω) ∂μ :=
        lintegral_tsum fun n ↦ (hF n).aemeasurable.ennreal_ofReal
      _ = _ := by
        congr 1
        funext n
        exact (ofReal_integral_eq_lintegral_ofReal (hF n) (.of_forall (hnF n))).symm
  have hc : Integrable (fun ω ↦ Real.cosh (X ω)) μ := by
    refine ⟨(Real.continuous_cosh.measurable.comp_aemeasurable hX).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ (Real.cosh_pos (X ω)).le), hL]
    exact hFs.tsum_ofReal_lt_top
  refine ⟨hc, ?_⟩
  have hsum : (∫ ω, Real.cosh (X ω) ∂μ) = ∑' n, ∫ ω, F n ω ∂μ := by
    simpa only [F, ← Real.cosh_eq_tsum] using
      (integral_tsum_of_summable_integral_norm hF (by
        simpa only [Real.norm_of_nonneg, hnF] using hFs)).symm
  have hexp : Real.exp (2 * b ^ 2) = ∑' n, A n := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have htail := ((summable_nat_add_iff 2).2 hFs).tsum_le_tsum
    (fun n ↦ hA (n + 2)) ((summable_nat_add_iff 2).2 hAs)
  rw [hsum, ← hFs.sum_add_tsum_nat_add 2, hexp, ← hAs.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [show (∫ ω, F 0 ω ∂μ) = 1 by simp [F],
    show (∫ ω, F 1 ω ∂μ) = (∫ ω, X ω ^ 2 ∂μ) / 2 by simp [F, integral_div],
    show A 0 = 1 by simp [A], show A 1 = 2 * b ^ 2 by simp [A]]
  linarith only [htail]

/-- Equation (4.3). For a symmetric variable with moment bound b√q, its exponential expectation
equals its hyperbolic cosine expectation and satisfies the stated bound. -/
theorem integral_exp_eq_cosh_le_of_moments
    (hs : IdentDistrib X (fun ω ↦ -X ω) μ μ)
    (hm : ∀ q : ℝ, 1 ≤ q → Integrable (fun ω ↦ |X ω| ^ q) μ ∧
      (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ b * Real.sqrt q) :
    Integrable (fun ω ↦ Real.exp (X ω)) μ ∧
      Integrable (fun ω ↦ Real.cosh (X ω)) μ ∧
      (∫ ω, Real.exp (X ω) ∂μ) = (∫ ω, Real.cosh (X ω) ∂μ) ∧
      (∫ ω, Real.cosh (X ω) ∂μ) ≤
        Real.exp (2 * b ^ 2) - 2 * b ^ 2 + (∫ ω, X ω ^ 2 ∂μ) / 2 := by
  obtain ⟨hc, hle⟩ := cosh_integral_series hs.aemeasurable_fst hm
  have he : Integrable (fun ω ↦ Real.exp (X ω)) μ := by
    refine (hc.const_mul 2).mono' (Real.measurable_exp.comp_aemeasurable
      hs.aemeasurable_fst).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.cosh_eq]
    linarith only [Real.exp_pos (-X ω)]
  have he' : Integrable (fun ω ↦ Real.exp (-X ω)) μ := by
    refine (hc.const_mul 2).mono' (Real.measurable_exp.comp_aemeasurable
      hs.aemeasurable_snd).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.cosh_eq]
    linarith only [Real.exp_pos (X ω)]
  refine ⟨he, hc, ?_, hle⟩
  have hsym := (hs.comp Real.measurable_exp).integral_eq
  simp only [Function.comp_apply] at hsym
  simp_rw [Real.cosh_eq]
  rw [integral_div, integral_add he he', ← hsym]
  ring

/-- Lemma 4.1 (log lower). The logarithmic exponential expectation is at least half the second
moment minus half the fourth power of the moment-bound constant. -/
theorem log_integral_exp_sub_half_second_moment_ge
    (hs : IdentDistrib X (fun ω ↦ -X ω) μ μ)
    (hm : ∀ q : ℝ, 1 ≤ q → Integrable (fun ω ↦ |X ω| ^ q) μ ∧
      (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ b * Real.sqrt q) :
    -(b ^ 4 / 2) ≤ Real.log (∫ ω, Real.exp (X ω) ∂μ) -
      (∫ ω, X ω ^ 2 ∂μ) / 2 := by
  obtain ⟨_, hc, heq, _⟩ := integral_exp_eq_cosh_le_of_moments hs hm
  have h₂ := even_moment_bound hm 1
  norm_num at h₂
  let t := (∫ ω, X ω ^ 2 ∂μ) / 2
  have ht : 0 ≤ t := div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)
  have ht' : t ≤ b ^ 2 := by dsimp [t]; linarith only [h₂.2]
  have hcosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq_tsum, ← (Real.hasSum_cosh x).summable.sum_add_tsum_nat_add 2]
    have htail : 0 ≤ ∑' n : ℕ, x ^ (2 * (n + 2)) / (Nat.factorial (2 * (n + 2)) : ℝ) :=
      tsum_nonneg fun n ↦ by rw [pow_mul]; positivity
    norm_num [Finset.sum_range_succ]
    linarith only [htail]
  have hmean : 1 + t ≤ ∫ ω, Real.cosh (X ω) ∂μ := by
    have h := integral_mono ((integrable_const 1).add (h₂.1.div_const 2)) hc
      (fun ω ↦ hcosh (X ω))
    simpa only [Pi.add_apply, integral_add (integrable_const 1) (h₂.1.div_const 2),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, t] using h
  have hlog := Real.le_log_one_add_of_nonneg ht
  have haux : t - t ^ 2 / 2 ≤ 2 * t / (t + 2) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [mul_nonneg (sq_nonneg t) ht]
  have hsq : t ^ 2 ≤ b ^ 4 := by
    simpa only [← pow_mul, Nat.reduceMul] using (pow_le_pow_left₀ ht ht' 2)
  rw [heq]
  have hmono := Real.log_le_log (by linarith only [ht] : 0 < 1 + t) hmean
  change -(b ^ 4 / 2) ≤ _ - t
  linarith only [hlog, haux, hsq, hmono]

end AZCondensed.Fresh.Shell
