module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import AZCondensed.Fresh.Sums2.Moments
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.Independence.Integration

/-! Quadratic expectations of independent centred summands. -/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace AZCondensed.Fresh.Multiplier

variable {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω}

/-- A sign-symmetric vector has zero mean. -/
theorem integral_eq_zero_of_identDistrib_neg {X : Ω → E}
    (hX : IdentDistrib X (fun ω ↦ -X ω) μ μ) : ∫ ω, X ω ∂μ = 0 := by
  have h := hX.integral_eq
  rw [integral_neg] at h
  have htwo : (2 : ℝ) • (∫ ω, X ω ∂μ) = 0 := by
    rw [two_smul, ← sub_neg_eq_add, ← h, sub_self]
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

variable [IsProbabilityMeasure μ]

section

variable [CompleteSpace E]

private theorem integral_bilin_sum_self {X : ι → Ω → E} {s : Finset ι}
    (hind : iIndepFun X μ) (hLp : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hc : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (∫ ω, B (∑ i ∈ s, X i ω) (∑ i ∈ s, X i ω) ∂μ) =
      ∑ i ∈ s, ∫ ω, B (X i ω) (X i ω) ∂μ := by
  classical
  have hi (i : ι) (his : i ∈ s) (j : ι) (hjs : j ∈ s) :
      Integrable (fun ω ↦ B (X i ω) (X j ω)) μ :=
    memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 (hLp i his) (hLp j hjs))
  simp_rw [map_sum, sum_apply]
  rw [integral_finsetSum s fun j hjs ↦ integrable_finsetSum s fun i his ↦ hi i his j hjs]
  refine Finset.sum_congr rfl fun j hjs ↦ ?_
  rw [integral_finsetSum s fun i his ↦ hi i his j hjs]
  apply Finset.sum_eq_single_of_mem j hjs
  intro i his hij
  rw [(hind.indepFun hij).integral_bilin ((hLp i his).integrable (by norm_num))
      ((hLp j hjs).integrable (by norm_num)) B, hc i his, map_zero,
    zero_apply]

/-- Proposition 4.5 (variance additivity). The mean of the quadratic contraction of a sum of
independent centred vectors is the sum of the individual means. -/
theorem integral_norm_sq_add_inner_sq_sum_of_indep
    {X : ι → Ω → E} (s : Finset ι) (hind : iIndepFun X μ)
    (hLp : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hc : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (p : ℝ) (η : E) :
    (∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 + (p - 2) * ⟪η, ∑ i ∈ s, X i ω⟫_ℝ ^ 2 ∂μ) =
      ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 + (p - 2) * ⟪η, X i ω⟫_ℝ ^ 2 ∂μ := by
  let L := innerSL ℝ η
  let I : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let B : E →L[ℝ] E →L[ℝ] ℝ :=
    I + (p - 2) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp L L
  have hB (x : E) : B x x = ‖x‖ ^ 2 + (p - 2) * ⟪η, x⟫_ℝ ^ 2 := by
    change ⟪x, x⟫_ℝ + (p - 2) * (⟪η, x⟫_ℝ * ⟪η, x⟫_ℝ) = _
    rw [real_inner_self_eq_norm_sq, pow_two ⟪η, x⟫_ℝ]
  simpa only [hB] using integral_bilin_sum_self hind hLp hc B

end

/-- Equation (4.35). For independent symmetric summands with moment growth `K √(q γ)`, the
logarithmic exponential moment of the projection has a fourth-order error. -/
theorem abs_log_integral_exp_inner_sum_sub_half_second_moment_le
    [Fintype ι] {X : ι → Ω → E} (hind : iIndepFun X μ)
    (hs : ∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) μ μ)
    {K γ p : ℝ} (hγ : 0 ≤ γ) (hp : 0 ≤ p) {η : E} (hη : ‖η‖ = 1)
    (hLp : ∀ i, MemLp (X i) 2 μ)
    (hm : ∀ i (q : ℝ), 1 ≤ q → Integrable (fun ω ↦ ‖X i ω‖ ^ q) μ ∧
      (∫ ω, ‖X i ω‖ ^ q ∂μ) ^ (1 / q) ≤ K * Real.sqrt (q * γ)) :
    Integrable (fun ω ↦ Real.exp (p * ⟪η, ∑ i, X i ω⟫_ℝ)) μ ∧
      |Real.log (∫ ω, Real.exp (p * ⟪η, ∑ i, X i ω⟫_ℝ) ∂μ) -
        p ^ 2 / 2 * (∫ ω, ⟪η, ∑ i, X i ω⟫_ℝ ^ 2 ∂μ)| ≤
        (4 * K ^ 4) * p ^ 4 * γ ^ 2 * Fintype.card ι := by
  let L : E →L[ℝ] ℝ := p • innerSL ℝ η
  let Y (i : ι) (ω : Ω) := L (X i ω)
  let b := p * K * Real.sqrt γ
  have hYi : iIndepFun Y μ := hind.comp (fun _ ↦ L) fun _ ↦ L.continuous.measurable
  have hYs (i : ι) : IdentDistrib (Y i) (fun ω ↦ -Y i ω) μ μ := by
    have h := (hs i).comp L.continuous.measurable
    change IdentDistrib (Y i) (fun ω ↦ L (-X i ω)) μ μ at h
    simpa only [map_neg, Y] using h
  have hdom (i : ι) (ω : Ω) : |Y i ω| ≤ p * ‖X i ω‖ := by
    change |p * ⟪η, X i ω⟫_ℝ| ≤ _
    rw [abs_mul, abs_of_nonneg hp]
    have hi := abs_real_inner_le_norm η (X i ω)
    rw [hη, one_mul] at hi
    exact mul_le_mul_of_nonneg_left hi hp
  have hYm (i : ι) (q : ℝ) (hq : 1 ≤ q) :
      Integrable (fun ω ↦ |Y i ω| ^ q) μ ∧
        (∫ ω, |Y i ω| ^ q ∂μ) ^ (1 / q) ≤ b * Real.sqrt q := by
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    have hpoint (ω : Ω) : |Y i ω| ^ q ≤ p ^ q * ‖X i ω‖ ^ q := by
      rw [← Real.mul_rpow hp (norm_nonneg _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hdom i ω) hq0.le
    have hmajor := (hm i q hq).1.const_mul (p ^ q)
    have hmeas : AEStronglyMeasurable (fun ω ↦ |Y i ω| ^ q) μ := by
      simp only [← Real.norm_eq_abs]
      exact (Real.continuous_rpow_const hq0.le).comp_aestronglyMeasurable
        (L.continuous.comp_aestronglyMeasurable (hLp i).aestronglyMeasurable).norm
    have hminor := hmajor.mono_nonneg hmeas (.of_forall fun _ ↦ by positivity) (.of_forall hpoint)
    refine ⟨hminor, ?_⟩
    have hI : 0 ≤ ∫ ω, ‖X i ω‖ ^ q ∂μ := integral_nonneg fun _ ↦ by positivity
    have he := integral_mono hminor hmajor hpoint
    rw [integral_const_mul] at he
    calc
      _ ≤ (p ^ q * (∫ ω, ‖X i ω‖ ^ q ∂μ)) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) he (by positivity)
      _ = p * (∫ ω, ‖X i ω‖ ^ q ∂μ) ^ (1 / q) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hp _) hI, ← Real.rpow_mul hp,
          mul_one_div_cancel hq0.ne', Real.rpow_one]
      _ ≤ p * (K * Real.sqrt (q * γ)) := mul_le_mul_of_nonneg_left (hm i q hq).2 hp
      _ = _ := by rw [Real.sqrt_mul hq0.le]; dsimp [b]; ring
  obtain ⟨hi, hlog⟩ := Sums2.abs_log_integral_exp_sum_sub_half_second_moment_le
    Y (fun _ ↦ b) hYi hYs hYm
  have hY₂ (i : ι) : MemLp (Y i) 2 μ := L.comp_memLp' (hLp i)
  have hc (i : ι) : ∫ ω, Y i ω ∂μ = 0 := integral_eq_zero_of_identDistrib_neg (hYs i)
  have hvar : (∫ ω, (∑ i, Y i ω) ^ 2 ∂μ) = ∑ i, ∫ ω, Y i ω ^ 2 ∂μ := by
    have happly (x : ℝ) : ContinuousLinearMap.mul ℝ ℝ x x = x ^ 2 := by
      rw [pow_two]
      rfl
    simpa only [happly] using integral_bilin_sum_self (s := Finset.univ) hYi (fun i _ ↦ hY₂ i)
        (fun i _ ↦ hc i) (ContinuousLinearMap.mul ℝ ℝ)
  rw [← hvar] at hlog
  have hsum (ω : Ω) : (∑ i, Y i ω) = p * ⟪η, ∑ i, X i ω⟫_ℝ := by
    change (∑ i, L (X i ω)) = L (∑ i, X i ω)
    rw [map_sum]
  simp_rw [hsum] at hi hlog
  simp_rw [mul_pow, integral_const_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlog
  refine ⟨hi, ?_⟩
  have hb : b ^ 4 = p ^ 4 * K ^ 4 * γ ^ 2 := by
    have hroot : (Real.sqrt γ) ^ 4 = γ ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hγ]
    dsimp [b]
    rw [mul_pow, mul_pow, hroot]
  rw [hb] at hlog
  let I := ∫ ω, ⟪η, ∑ i, X i ω⟫_ℝ ^ 2 ∂μ
  rw [show (p ^ 2 * I) / 2 = p ^ 2 / 2 * I by ring,
    show 4 * (Fintype.card ι * (p ^ 4 * K ^ 4 * γ ^ 2)) =
      (4 * K ^ 4) * p ^ 4 * γ ^ 2 * Fintype.card ι by ring] at hlog
  exact hlog

end AZCondensed.Fresh.Multiplier
