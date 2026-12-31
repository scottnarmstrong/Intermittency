module

public import AZCondensed.Fresh.Sums.Exponential
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.IdentDistribIndep

/-! # Logarithmic and absolute moments of independent symmetric sums -/

public section

open MeasureTheory ProbabilityTheory

namespace AZCondensed.Fresh.Sums2

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Lemma 4.1 (log sum). The error in the logarithmic exponential expectation of the sum is bounded
by four times the sum of the fourth powers of the moment-bound constants. -/
theorem abs_log_integral_exp_sum_sub_half_second_moment_le
    (X : ι → Ω → ℝ) (b : ι → ℝ)
    (hind : iIndepFun X μ)
    (hs : ∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) μ μ)
    (hm : ∀ i (q : ℝ), 1 ≤ q → Integrable (fun ω ↦ |X i ω| ^ q) μ ∧
      (∫ ω, |X i ω| ^ q ∂μ) ^ (1 / q) ≤ b i * Real.sqrt q) :
    Integrable (fun ω ↦ Real.exp (∑ i, X i ω)) μ ∧
      |Real.log (∫ ω, Real.exp (∑ i, X i ω) ∂μ) -
        (∑ i, ∫ ω, X i ω ^ 2 ∂μ) / 2| ≤ 4 * ∑ i, b i ^ 4 := by
  have he (i : ι) := (Shell.integral_exp_eq_cosh_le_of_moments (hs i) (hm i)).1
  have hp (i : ι) : 0 < ∫ ω, Real.exp (X i ω) ∂μ := integral_exp_pos (he i)
  have hfactor : (∫ ω, Real.exp (∑ i, X i ω) ∂μ) =
      ∏ i, ∫ ω, Real.exp (X i ω) ∂μ := by
    simp_rw [Real.exp_sum]
    exact hind.integral_fun_prod_comp (fun i ↦ (hs i).aemeasurable_fst)
      (fun _ ↦ Real.measurable_exp.aestronglyMeasurable)
  refine ⟨?_, ?_⟩
  · by_contra hn
    rw [integral_undef hn] at hfactor
    exact (ne_of_gt (Finset.prod_pos fun i _ ↦ hp i)) hfactor.symm
  rw [hfactor, Real.log_prod (fun i _ ↦ (hp i).ne'), Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |Real.log (∫ ω, Real.exp (X i ω) ∂μ) - (∫ ω, X i ω ^ 2 ∂μ) / 2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 4 * b i ^ 4 := by
      apply Finset.sum_le_sum
      intro i _
      exact abs_le.2 ⟨by
        linarith only [Shell.log_integral_exp_sub_half_second_moment_ge (hs i) (hm i),
          pow_nonneg (sq_nonneg (b i)) 2, show (b i ^ 2) ^ 2 = b i ^ 4 by ring],
        Sums.log_integral_exp_sub_half_second_moment_le (hs i) (hm i)⟩
    _ = _ := (Finset.mul_sum ..).symm

private theorem normalized_moment_sum_le
    (X : ι → Ω → ℝ) (b : ι → ℝ)
    (hind : iIndepFun X μ)
    (hs : ∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) μ μ)
    (hm : ∀ i (q : ℝ), 1 ≤ q → Integrable (fun ω ↦ |X i ω| ^ q) μ ∧
      (∫ ω, |X i ω| ^ q ∂μ) ^ (1 / q) ≤ b i * Real.sqrt q)
    (hb : ∑ i, b i ^ 2 = 1) (q : ℝ) (hq : 1 ≤ q) :
    Integrable (fun ω ↦ |∑ i, X i ω| ^ q) μ ∧
      (∫ ω, |∑ i, X i ω| ^ q ∂μ) ^ (1 / q) ≤ (2 * Real.exp 2) * Real.sqrt q := by
  obtain ⟨he, heq, hle⟩ := Sums.integral_exp_sqrt_mul_sum_le X b hind hs hm hb q hq
  have hsSum : IdentDistrib (fun ω ↦ ∑ i, X i ω) (fun ω ↦ -∑ i, X i ω) μ μ := by
    have h := (IdentDistrib.pi hs hind
      (hind.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg)).comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
    change IdentDistrib (fun ω ↦ ∑ i, X i ω) (fun ω ↦ ∑ i, -X i ω) μ μ at h
    simpa only [Finset.sum_neg_distrib] using h
  have hsExp := hsSum.comp (show Measurable (fun x : ℝ ↦ Real.exp (Real.sqrt q * x)) from
    Real.measurable_exp.comp (measurable_const.mul measurable_id))
  change IdentDistrib (fun ω ↦ Real.exp (Real.sqrt q * ∑ i, X i ω))
    (fun ω ↦ Real.exp (Real.sqrt q * -(∑ i, X i ω))) μ μ at hsExp
  have heNeg : Integrable (fun ω ↦ Real.exp (-(Real.sqrt q * ∑ i, X i ω))) μ := by
    simpa only [Function.comp_apply, mul_neg] using hsExp.integrable_iff.mp he
  have hq0 : 0 < q := by linarith
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  let B := (Real.sqrt q) ^ q
  have hbound (ω : Ω) : |∑ i, X i ω| ^ q ≤ B *
      (Real.exp (Real.sqrt q * ∑ i, X i ω) +
        Real.exp (-(Real.sqrt q * ∑ i, X i ω))) := by
    let t := ∑ i, X i ω
    have h := Real.add_one_le_exp (|t| / Real.sqrt q)
    have h' : |t| / Real.sqrt q ≤ Real.exp (|t| / Real.sqrt q) := by linarith
    have hpow := Real.rpow_le_rpow (div_nonneg (abs_nonneg t) hsq.le) h' hq0.le
    rw [Real.div_rpow (abs_nonneg t) hsq.le, ← Real.exp_mul] at hpow
    have harg : |t| / Real.sqrt q * q = Real.sqrt q * |t| := by
      calc
        _ = |t| / Real.sqrt q * (Real.sqrt q) ^ 2 := by rw [Real.sq_sqrt hq0.le]
        _ = _ := by field_simp
    rw [harg, div_le_iff₀ (Real.rpow_pos_of_pos hsq q)] at hpow
    have hExp : Real.exp (Real.sqrt q * |t|) ≤
        Real.exp (Real.sqrt q * t) + Real.exp (-(Real.sqrt q * t)) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [abs_of_nonpos ht, mul_neg]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    exact hpow.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hExp (Real.rpow_nonneg hsq.le q)))
  have hdom := (he.add heNeg).const_mul B
  have hi : Integrable (fun ω ↦ |∑ i, X i ω| ^ q) μ := hdom.mono'
    (hsSum.aemeasurable_fst.norm.pow aemeasurable_const).aestronglyMeasurable
    (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hbound ω)
  refine ⟨hi, ?_⟩
  have hI := integral_mono hi hdom hbound
  simp only [Pi.add_apply, integral_const_mul, integral_add he heNeg] at hI
  have hsym : (∫ ω, Real.exp (Real.sqrt q * ∑ i, X i ω) ∂μ) =
      ∫ ω, Real.exp (-(Real.sqrt q * ∑ i, X i ω)) ∂μ := by
    simpa only [Function.comp_apply, mul_neg] using hsExp.integral_eq
  rw [← hsym] at hI
  have hpow := Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (hI.trans (mul_le_mul_of_nonneg_left (add_le_add (heq.trans_le hle) (heq.trans_le hle))
      (Real.rpow_nonneg hsq.le q))) (by positivity : 0 ≤ 1 / q)
  have htwo : (2 : ℝ) ^ (1 / q) ≤ 2 := by
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_iff₀ hq0).2 (by simpa using hq))
  rw [← two_mul, Real.mul_rpow (Real.rpow_nonneg hsq.le _) (by positivity),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_nonneg _),
    one_div, Real.rpow_rpow_inv hsq.le hq0.ne', ← Real.exp_mul] at hpow
  have harg : 2 * q * q⁻¹ = 2 := by field_simp
  rw [harg, ← one_div] at hpow
  exact hpow.trans (by
    calc
      _ ≤ Real.sqrt q * (2 * Real.exp 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)) hsq.le
      _ = _ := mul_comm ..)

/-- Lemma 4.1 (moment sum). Absolute moments of a finite independent symmetric sum are bounded by
the square root of their order times the square root of the sum of squared moment constants, with a
universal multiplicative constant. -/
theorem exists_integral_abs_sum_rpow_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
        {μ : Measure Ω} [IsProbabilityMeasure μ]
        (X : ι → Ω → ℝ) (b : ι → ℝ)
        (_ : iIndepFun X μ)
        (_ : ∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) μ μ)
        (_ : ∀ i (q : ℝ), 1 ≤ q → Integrable (fun ω ↦ |X i ω| ^ q) μ ∧
          (∫ ω, |X i ω| ^ q ∂μ) ^ (1 / q) ≤ b i * Real.sqrt q)
        (q : ℝ), 1 ≤ q →
        Integrable (fun ω ↦ |∑ i, X i ω| ^ q) μ ∧
          (∫ ω, |∑ i, X i ω| ^ q ∂μ) ^ (1 / q) ≤
            C * Real.sqrt q * Real.sqrt (∑ i, b i ^ 2) := by
  refine ⟨2 * Real.exp 2, by positivity, ?_⟩
  intro Ω ι _ _ μ _ X b hind hs hm q hq
  classical
  let s := Real.sqrt (∑ i, b i ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = ∑ i, b i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hq0 : 0 < q := by linarith
  by_cases hz : s = 0
  · have hb (i : ι) : b i = 0 := by
      have h := Finset.single_le_sum (f := fun i ↦ b i ^ 2) (fun i _ ↦ sq_nonneg (b i)) (Finset.mem_univ i)
      rw [← hs2, hz] at h
      nlinarith
    have hX (i : ι) : X i =ᵐ[μ] 0 := by
      obtain ⟨hi, hle⟩ := hm i 1 le_rfl
      simp only [Real.rpow_one, one_div, inv_one, Real.sqrt_one, mul_one, hb i] at hi hle
      have hzero : (∫ ω, |X i ω| ∂μ) = 0 := le_antisymm hle (integral_nonneg fun _ ↦ abs_nonneg _)
      have ha := (integral_eq_zero_iff_of_nonneg (fun ω ↦ abs_nonneg (X i ω)) hi).1 hzero
      filter_upwards [ha] with ω hω
      exact abs_eq_zero.1 hω
    have hsum : (fun ω ↦ |∑ i, X i ω| ^ q) =ᵐ[μ] 0 := by
      filter_upwards [ae_all_iff.2 hX] with ω hω
      simp [show (∑ i, X i ω) = 0 from Finset.sum_eq_zero fun i _ ↦ hω i, Real.zero_rpow hq0.ne']
    refine ⟨(integrable_zero _ _ _).congr hsum.symm, ?_⟩
    rw [integral_congr_ae hsum]
    change (∫ _ : Ω, (0 : ℝ) ∂μ) ^ (1 / q) ≤ _
    rw [integral_zero, Real.zero_rpow (by positivity : (1 / q : ℝ) ≠ 0)]
    exact mul_nonneg (by positivity) hs0
  let Y : ι → Ω → ℝ := fun i ω ↦ s⁻¹ * X i ω
  let a : ι → ℝ := fun i ↦ s⁻¹ * b i
  have hY : iIndepFun Y μ := hind.comp (fun _ x ↦ s⁻¹ * x) fun _ ↦ measurable_const.mul measurable_id
  have hsym (i : ι) : IdentDistrib (Y i) (fun ω ↦ -Y i ω) μ μ := by
    have h := (hs i).comp (show Measurable (fun x : ℝ ↦ s⁻¹ * x) from measurable_const.mul measurable_id)
    change IdentDistrib (fun ω ↦ s⁻¹ * X i ω) (fun ω ↦ s⁻¹ * -X i ω) μ μ at h
    simpa only [Y, mul_neg] using h
  have hmoment (i : ι) (r : ℝ) (hr : 1 ≤ r) :
      Integrable (fun ω ↦ |Y i ω| ^ r) μ ∧
        (∫ ω, |Y i ω| ^ r ∂μ) ^ (1 / r) ≤ a i * Real.sqrt r := by
    obtain ⟨hi, hle⟩ := hm i r hr
    simp_rw [Y, abs_mul, abs_of_nonneg (inv_nonneg.mpr hs0),
      Real.mul_rpow (inv_nonneg.mpr hs0) (abs_nonneg _)]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hs0) _)
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _), one_div,
      Real.rpow_rpow_inv (inv_nonneg.mpr hs0) (by linarith), ← one_div]
    change _ ≤ (s⁻¹ * b i) * Real.sqrt r
    rw [mul_assoc]
    simpa only [one_div] using mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hs0)
  have ha : ∑ i, a i ^ 2 = 1 := by
    simp only [a, mul_pow]
    rw [← Finset.mul_sum, ← hs2, ← mul_pow, inv_mul_cancel₀ hz, one_pow]
  obtain ⟨hi, hle⟩ := normalized_moment_sum_le Y a hY hsym hmoment ha q hq
  have he (ω : Ω) : |∑ i, X i ω| ^ q = s ^ q * |∑ i, Y i ω| ^ q := by
    rw [← Real.mul_rpow hs0 (abs_nonneg _), ← abs_of_nonneg hs0, ← abs_mul]
    congr 2
    simp only [Y, ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  simp_rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hs0 _)
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _), one_div,
    Real.rpow_rpow_inv hs0 hq0.ne', ← one_div, mul_comm s]
  exact mul_le_mul_of_nonneg_right hle hs0

end AZCondensed.Fresh.Sums2
