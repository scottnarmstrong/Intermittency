module

public import AnomalousScaling.Common.SubGaussian.Basic
public import Mathlib.Probability.Moments.SubGaussian
import AnomalousScaling.Common.SubGaussian.Moments
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hoeffding's inequality for the sub-Gaussian norm

The sub-Gaussian norm of a centred real variable is comparable to the parameter in Mathlib's
`ProbabilityTheory.HasSubgaussianMGF`, and so AZ, Lemma 5.8(b) (Vershynin, Proposition 2.6.1)
follows from the additivity of that parameter over independent variables.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace AnomalousScaling.SubGaussian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- The elementary inequality `eˣ ≤ x + e^{x²}`. -/
private theorem exp_le_add_exp_sq (x : ℝ) : Real.exp x ≤ x + Real.exp (x ^ 2) := by
  have hq := Real.add_one_le_exp (x ^ 2)
  rcases le_or_gt |x| 1 with h | h
  · have := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)
    linarith
  rcases lt_abs.1 h with h1 | h1
  · have : Real.exp x ≤ Real.exp (x ^ 2) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  · have : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith

/-- A centred variable with an admissible scale `K` has a sub-Gaussian moment generating
function with parameter `4 K²`. -/
private theorem hasSubgaussianMGF_of_lintegral_le (hX : AEMeasurable X μ)
    (h0 : ∫ ω, X ω ∂μ = 0) {K : ℝ} (hK : 0 < K)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / K ^ 2)) ∂μ ≤ 2) :
    HasSubgaussianMGF X (4 * K.toNNReal ^ 2) μ := by
  simp only [Real.norm_eq_abs, sq_abs] at h
  set S := fun ω => Real.exp (X ω ^ 2 / K ^ 2) with hSdef
  have hS : Integrable S μ := by
    refine ⟨(by fun_prop : AEMeasurable S μ).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (Real.exp_pos _).le)).2 ?_⟩
    exact h.trans_lt ENNReal.ofNat_lt_top
  have hS2 : ∫ ω, S ω ∂μ ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le) hS.1]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using h)
  -- the linear exponential is dominated by the square exponential
  have hdom (t x : ℝ) : Real.exp (t * x) ≤
      Real.exp (t ^ 2 * K ^ 2 / 2) * Real.exp (x ^ 2 / K ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : 0 ≤ (t * K - x / K) ^ 2 / 2 := by positivity
    have h2 : (t * K - x / K) ^ 2 / 2
        = t ^ 2 * K ^ 2 / 2 + x ^ 2 / K ^ 2 / 2 - t * x := by
      field_simp
      ring
    have h3 : 0 ≤ x ^ 2 / K ^ 2 := by positivity
    linarith
  have hE (t : ℝ) : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    refine (hS.const_mul (Real.exp (t ^ 2 * K ^ 2 / 2))).mono'
      (by fun_prop : AEMeasurable (fun ω => Real.exp (t * X ω)) μ).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact hdom t (X ω)
  have hXi : Integrable X μ := by
    refine (hS.const_mul K).mono' hX.aestronglyMeasurable (.of_forall fun ω => ?_)
    have h1 : |X ω| / K ≤ S ω := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have : (|X ω| / K) ^ 2 = X ω ^ 2 / K ^ 2 := by rw [div_pow, sq_abs]
      nlinarith [sq_nonneg (|X ω| / K - 1)]
    rw [Real.norm_eq_abs]
    exact (div_le_iff₀' hK).1 h1
  refine ⟨hE, fun t => ?_⟩
  have hc : ((4 * K.toNNReal ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2 = 2 * (t ^ 2 * K ^ 2) := by
    push_cast
    rw [Real.coe_toNNReal K hK.le]
    ring
  rw [hc]
  set p := t ^ 2 * K ^ 2 with hp
  have hp0 : 0 ≤ p := by positivity
  rcases le_or_gt p 1 with hp1 | hp1
  · have hpt (ω : Ω) : Real.exp (t * X ω) ≤ t * X ω + (p * S ω + (1 - p)) := by
      refine (exp_le_add_exp_sq _).trans (add_le_add_right ?_ _)
      have := convexOn_exp.2 (Set.mem_univ (X ω ^ 2 / K ^ 2)) (Set.mem_univ 0) hp0
        (sub_nonneg.2 hp1) (add_sub_cancel p 1)
      have e : p * (X ω ^ 2 / K ^ 2) = (t * X ω) ^ 2 := by
        rw [hp]
        field_simp
      simpa only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one, e] using this
    have hi : Integrable (fun ω => p * S ω + (1 - p)) μ :=
      (hS.const_mul p).add (integrable_const _)
    calc mgf X μ t ≤ ∫ ω, t * X ω + (p * S ω + (1 - p)) ∂μ :=
          integral_mono (hE t) ((hXi.const_mul t).add hi) hpt
      _ = p * ∫ ω, S ω ∂μ + (1 - p) := by
          rw [integral_add (hXi.const_mul t) hi,
            integral_add (hS.const_mul p) (integrable_const _), integral_const_mul,
            integral_const_mul, h0]
          simp
      _ ≤ p + 1 := by nlinarith
      _ ≤ Real.exp p := Real.add_one_le_exp p
      _ ≤ Real.exp (2 * p) := Real.exp_le_exp.2 (by linarith)
  · calc mgf X μ t ≤ ∫ ω, Real.exp (p / 2) * S ω ∂μ :=
          integral_mono (hE t) (hS.const_mul _) fun ω => hdom t (X ω)
      _ ≤ Real.exp (p / 2) * 2 := by
          rw [integral_const_mul]
          gcongr
      _ ≤ Real.exp (p / 2) * Real.exp p := by
          gcongr
          linarith [Real.add_one_le_exp p]
      _ ≤ Real.exp (2 * p) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)

/-- A real variable with a sub-Gaussian moment generating function with parameter `c` has
`‖X‖_{ψ₂} ≤ √(12 c)`. -/
theorem psi2Norm_le_of_hasSubgaussianMGF {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) :
    psi2Norm X μ ≤ ENNReal.ofReal √(12 * c) := by
  have hX : AEMeasurable X μ := h.aemeasurable
  have h0 : √(12 * (c : ℝ)) = √(12 * c) + 0 := (add_zero _).symm
  rw [h0]
  refine le_ofReal_of_forall_pos (f := fun ε => √(12 * c) + ε) (by fun_prop) fun ε hε => ?_
  have ht : 0 < √(12 * (c : ℝ)) + ε := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
  have htc : 12 * (c : ℝ) ≤ (√(12 * c) + ε) ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ 12 * (c : ℝ) by positivity)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (12 * (c : ℝ))) hε.le]
  generalize √(12 * (c : ℝ)) + ε = t at ht htc ⊢
  refine psi2Norm_le_of_lintegral_le ht (lintegral_exp_sq_le_two_of_even_moments
    hX.aestronglyMeasurable ht fun n hn => ?_)
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = t ^ 2 / 12 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set l := √(2 * n / b) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hl2 : l ^ 2 = 2 * n / b := Real.sq_sqrt (by positivity)
  have hmgf (s : ℝ) (hs : s ^ 2 = l ^ 2) : mgf X μ s ≤ Real.exp 1 ^ n := by
    refine (h.mgf_le s).trans ?_
    rw [Real.exp_one_pow, hs, hl2]
    refine Real.exp_le_exp.2 ?_
    have hcb : (c : ℝ) ≤ b := by rw [hb]; linarith
    calc (c : ℝ) * (2 * n / b) / 2 ≤ b * (2 * n / b) / 2 := by gcongr
      _ = n := by field_simp
  set C := ((2 * n)! : ℝ) / (l ^ 2) ^ n with hC
  have hC0 : 0 ≤ C := by positivity
  have hpt (ω : Ω) : (‖X ω‖ ^ 2) ^ n ≤
      C * (Real.exp (l * X ω) + Real.exp (-l * X ω)) := by
    have h1 := Real.pow_div_factorial_le_exp |l * X ω| (abs_nonneg _) (2 * n)
    have h2 : Real.exp |l * X ω| ≤ Real.exp (l * X ω) + Real.exp (-l * X ω) := by
      rw [neg_mul]
      exact Real.exp_abs_le _
    have h3 := (div_le_iff₀' (by positivity)).1 (h1.trans h2)
    rw [pow_mul, sq_abs, mul_pow, mul_pow] at h3
    rw [Real.norm_eq_abs, sq_abs, hC, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    exact h3
  have hi : Integrable (fun ω => C * (Real.exp (l * X ω) + Real.exp (-l * X ω))) μ :=
    ((h.integrable_exp_mul l).add (h.integrable_exp_mul (-l))).const_mul C
  have hint : ∫ ω, C * (Real.exp (l * X ω) + Real.exp (-l * X ω)) ∂μ
      ≤ C * (2 * Real.exp 1 ^ n) := by
    rw [integral_const_mul, integral_add (h.integrable_exp_mul l) (h.integrable_exp_mul (-l))]
    have h1 := hmgf l rfl
    have h2 := hmgf (-l) (neg_sq l)
    simp only [mgf] at h1 h2
    exact mul_le_mul_of_nonneg_left (by linarith) hC0
  have harith : C * (2 * Real.exp 1 ^ n) ≤ n ! * (t ^ 2 / 2) ^ n := by
    have hfac : ((2 * n)! : ℝ) ≤ n ! * (2 * n) ^ n := by
      have h1 : (2 * n)! ≤ n ! * (2 * n) ^ n := by
        rw [two_mul, ← Nat.factorial_mul_ascFactorial]
        exact Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _)
      exact_mod_cast h1
    have he : 2 * Real.exp 1 ^ n ≤ 6 ^ n := by
      calc 2 * Real.exp 1 ^ n ≤ 2 ^ n * 3 ^ n :=
            mul_le_mul (le_self_pow₀ one_le_two hn) (pow_le_pow_left₀ (Real.exp_nonneg 1)
              Real.exp_one_lt_three.le n) (by positivity) (by positivity)
        _ = 6 ^ n := by rw [← mul_pow]; norm_num
    have ht2 : t ^ 2 / 2 = 6 * b := by rw [hb]; ring
    calc C * (2 * Real.exp 1 ^ n) ≤ (n ! * (2 * n) ^ n / (l ^ 2) ^ n) * 6 ^ n := by
          rw [hC]
          gcongr
      _ = n ! * (t ^ 2 / 2) ^ n := by
          rw [mul_div_assoc, ← div_pow, mul_assoc, ← mul_pow, hl2, ht2]
          congr 2
          field_simp
  calc ∫⁻ ω, ENNReal.ofReal ((‖X ω‖ ^ 2) ^ n) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (C * (Real.exp (l * X ω) + Real.exp (-l * X ω))) ∂μ :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (∫ ω, C * (Real.exp (l * X ω) + Real.exp (-l * X ω)) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ =>
          mul_nonneg hC0 (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hint.trans harith)

/-- **Hoeffding's inequality** (AZ, Lemma 5.8(b)): for independent centred real variables,
`‖∑ Xᵢ‖²_{ψ₂} ≤ 48 ∑ ‖Xᵢ‖²_{ψ₂}`. -/
theorem psi2Norm_sum_sq_le_of_iIndepFun {ι : Type*} {X : ι → Ω → ℝ} (hind : iIndepFun X μ)
    (s : Finset ι) (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (h0 : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) :
    psi2Norm (fun ω => ∑ i ∈ s, X i ω) μ ^ 2 ≤ 48 * ∑ i ∈ s, psi2Norm (X i) μ ^ 2 := by
  by_cases htop : ∃ i ∈ s, psi2Norm (X i) μ = ⊤
  · obtain ⟨i, hi, htop⟩ := htop
    rw [ENNReal.sum_eq_top.2 ⟨i, hi, by rw [htop]; rfl⟩, ENNReal.mul_top (by norm_num)]
    exact le_top
  push Not at htop
  set a := fun i => (psi2Norm (X i) μ).toReal
  have hsum : psi2Norm (fun ω => ∑ i ∈ s, X i ω) μ
      ≤ ENNReal.ofReal √(48 * ∑ i ∈ s, (a i + 0) ^ 2) := by
    refine le_ofReal_of_forall_pos (f := fun ε => √(48 * ∑ i ∈ s, (a i + ε) ^ 2))
      (by fun_prop) fun ε hε => ?_
    have hpos (i : ι) : 0 < a i + ε := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
    have hg := HasSubgaussianMGF.sum_of_iIndepFun hind (s := s)
      (c := fun i => 4 * (a i + ε).toNNReal ^ 2) fun i hi =>
        hasSubgaussianMGF_of_lintegral_le (hX i hi) (h0 i hi) (hpos i)
          (lintegral_exp_sq_le_two_of_ne_top (htop i hi) hε)
    refine (psi2Norm_le_of_hasSubgaussianMGF hg).trans_eq ?_
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.coe_toNNReal _ (hpos i).le]
    ring
  simp only [add_zero] at hsum
  refine (pow_le_pow_left' hsum 2).trans_eq ?_
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (htop i hi)]

end AnomalousScaling.SubGaussian
