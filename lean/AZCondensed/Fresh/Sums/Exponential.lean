module

public import AZCondensed.Fresh.Shell.Exponential
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Exponential bounds for independent symmetric variables -/

public section

open MeasureTheory ProbabilityTheory

namespace AZCondensed.Fresh.Sums

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {b : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem half_second_moment_le
    (hm : ∀ q : ℝ, 1 ≤ q → Integrable (fun ω ↦ |X ω| ^ q) μ ∧
      (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ b * Real.sqrt q) :
    (∫ ω, X ω ^ 2 ∂μ) / 2 ≤ b ^ 2 := by
  have h := (hm 2 (by norm_num)).2
  simp only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs] at h
  have hI : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hn := (Real.rpow_nonneg hI (1 / 2)).trans h
  rw [one_div, Real.rpow_inv_le_iff_of_pos hI hn (by norm_num),
    Real.rpow_natCast, mul_pow, Real.sq_sqrt (by positivity)] at h
  norm_num at h
  linarith only [h]

/-- Lemma 4.1 (log upper). The logarithmic exponential expectation is bounded above by half the
second moment plus four times the fourth power of the moment-bound constant. -/
theorem log_integral_exp_sub_half_second_moment_le
    (hs : IdentDistrib X (fun ω ↦ -X ω) μ μ)
    (hm : ∀ q : ℝ, 1 ≤ q → Integrable (fun ω ↦ |X ω| ^ q) μ ∧
      (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ b * Real.sqrt q) :
    Real.log (∫ ω, Real.exp (X ω) ∂μ) - (∫ ω, X ω ^ 2 ∂μ) / 2 ≤ 4 * b ^ 4 := by
  obtain ⟨he, _, heq, hle⟩ := Shell.integral_exp_eq_cosh_le_of_moments hs hm
  let t := (∫ ω, X ω ^ 2 ∂μ) / 2
  have ht : 0 ≤ t := div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)
  have ht' : t ≤ b ^ 2 := half_second_moment_le hm
  let A := ∫ ω, Real.exp (X ω) ∂μ
  have hA : 0 < A := integral_exp_pos he
  have hupper : A ≤ Real.exp (2 * b ^ 2) - 2 * b ^ 2 + t := heq.trans_le hle
  let u := 2 * b ^ 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hut : 0 ≤ u - t := by dsimp [u]; linarith only [ht', sq_nonneg b]
  have hscaled : A * Real.exp (-u) ≤ 1 - (u - t) * Real.exp (-u) := by
    calc
      _ ≤ (Real.exp u - u + t) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hupper (Real.exp_nonneg _)
      _ = _ := by
        have hprod : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linear_combination hprod
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hA (Real.exp_pos (-u)))
  rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hdiff : 1 - Real.exp (-u) ≤ u := by linarith only [Real.add_one_le_exp (-u)]
  calc
    Real.log A - t ≤ (u - t) * (1 - Real.exp (-u)) := by linarith only [hscaled, hlog]
    _ ≤ (u - t) * u := mul_le_mul_of_nonneg_left hdiff hut
    _ ≤ u * u := mul_le_mul_of_nonneg_right (sub_le_self _ ht) hu
    _ = 4 * b ^ 4 := by dsimp [u]; ring

omit [IsProbabilityMeasure μ] in
private theorem scale_moment_bound
    (hm : ∀ q : ℝ, 1 ≤ q → Integrable (fun ω ↦ |X ω| ^ q) μ ∧
      (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ b * Real.sqrt q)
    {c : ℝ} (hc : 0 ≤ c) (q : ℝ) (hq : 1 ≤ q) :
    Integrable (fun ω ↦ |c * X ω| ^ q) μ ∧
      (∫ ω, |c * X ω| ^ q ∂μ) ^ (1 / q) ≤ (c * b) * Real.sqrt q := by
  obtain ⟨hi, hle⟩ := hm q hq
  have he (ω : Ω) : |c * X ω| ^ q = c ^ q * |X ω| ^ q := by
    rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
  simp_rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hc _) (integral_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _), one_div, Real.rpow_rpow_inv hc (by linarith)]
  rw [mul_assoc, ← one_div]
  exact mul_le_mul_of_nonneg_left hle hc

/-- Equation (4.4). For a normalized finite independent family of symmetric variables, the
exponential expectation of the scaled sum factors and is at most exp(2q). -/
theorem integral_exp_sqrt_mul_sum_le {ι : Type*} [Fintype ι]
    (X : ι → Ω → ℝ) (b : ι → ℝ)
    (hind : iIndepFun X μ)
    (hs : ∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) μ μ)
    (hm : ∀ i (q : ℝ), 1 ≤ q → Integrable (fun ω ↦ |X i ω| ^ q) μ ∧
      (∫ ω, |X i ω| ^ q ∂μ) ^ (1 / q) ≤ b i * Real.sqrt q)
    (hb : ∑ i, b i ^ 2 = 1) (q : ℝ) (hq : 1 ≤ q) :
    Integrable (fun ω ↦ Real.exp (Real.sqrt q * ∑ i, X i ω)) μ ∧
      (∫ ω, Real.exp (Real.sqrt q * ∑ i, X i ω) ∂μ) =
        (∏ i, ∫ ω, Real.exp (Real.sqrt q * X i ω) ∂μ) ∧
      (∏ i, ∫ ω, Real.exp (Real.sqrt q * X i ω) ∂μ) ≤ Real.exp (2 * q) := by
  let c := Real.sqrt q
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hscaled (i : ι) : IdentDistrib (fun ω ↦ c * X i ω) (fun ω ↦ -(c * X i ω)) μ μ := by
    have h := (hs i).comp (show Measurable (fun x : ℝ ↦ c * x) from measurable_const.mul measurable_id)
    change IdentDistrib (fun ω ↦ c * X i ω) (fun ω ↦ c * -X i ω) μ μ at h
    simpa only [mul_neg] using h
  have he (i : ι) := Shell.integral_exp_eq_cosh_le_of_moments (hscaled i) (scale_moment_bound (hm i) hc)
  have hle (i : ι) : (∫ ω, Real.exp (c * X i ω) ∂μ) ≤ Real.exp (2 * q * b i ^ 2) := by
    obtain ⟨_, _, heq, hle⟩ := he i
    have h₂ := half_second_moment_le (scale_moment_bound (hm i) hc)
    have haux : 2 * (c * b i) ^ 2 = 2 * q * b i ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ q)]
      ring
    rw [← haux]
    linarith only [heq, hle, h₂, sq_nonneg (c * b i)]
  have hpos (i : ι) : 0 < ∫ ω, Real.exp (c * X i ω) ∂μ := integral_exp_pos (he i).1
  have hfactor : (∫ ω, Real.exp (c * ∑ i, X i ω) ∂μ) =
      ∏ i, ∫ ω, Real.exp (c * X i ω) ∂μ := by
    simp_rw [Finset.mul_sum, Real.exp_sum]
    exact hind.integral_fun_prod_comp (fun i ↦ (hs i).aemeasurable_fst)
      (fun _ ↦ (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable)
  refine ⟨?_, hfactor, ?_⟩
  · by_contra hn
    rw [integral_undef hn] at hfactor
    exact (ne_of_gt (Finset.prod_pos fun i _ ↦ hpos i)) hfactor.symm
  calc
    _ ≤ ∏ i, Real.exp (2 * q * b i ^ 2) :=
      Finset.prod_le_prod₀ (fun i _ ↦ (hpos i).le) (fun i _ ↦ hle i)
    _ = _ := by rw [← Real.exp_sum, ← Finset.mul_sum, hb, mul_one]

end AZCondensed.Fresh.Sums
