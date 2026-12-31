module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
import AZCondensed.Fresh.Multiplier.MomentError
import AZCondensed.Fresh.Multiplier.MomentUpper
import AZCondensed.Fresh.Multiplier.MomentLower
import AZCondensed.Fresh.Multiplier.Logarithm

/-! Quantitative norm and logarithmic moment corrections from the second and
sixth moments of a centred perturbation. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace AZCondensed.Fresh.Multiplier

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → E} {η : E} {δ p A B D : ℝ}

/-- Equation (4.38). The difference between the norm and exponential moments has the indicated
quadratic part, with a cubic error in the scale of the perturbation. -/
theorem abs_integral_norm_add_rpow_sub_exp_sub_quadratic_le_scale
    (hp : 2 ≤ p) (hη : ‖η‖ = 1) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hX : MemLp X 2 μ) (h6 : Integrable (fun ω ↦ ‖X ω‖ ^ 6) μ)
    (he : Integrable (fun ω ↦ Real.exp (2 * p * ‖X ω‖)) μ)
    (h6le : Real.sqrt (∫ ω, ‖X ω‖ ^ 6 ∂μ) ≤ B * δ ^ (3 / 2 : ℝ))
    (hele : Real.sqrt (∫ ω, Real.exp (2 * p * ‖X ω‖) ∂μ) ≤ D) :
    |(∫ ω, ‖η + X ω‖ ^ p ∂μ) - (∫ ω, Real.exp (p * ⟪η, X ω⟫_ℝ) ∂μ) -
      p / 2 * (∫ ω, ‖X ω‖ ^ 2 - 2 * ⟪η, X ω⟫_ℝ ^ 2 ∂μ)| ≤
        (2 * B * D) * p ^ 2 * δ ^ (3 / 2 : ℝ) := by
  obtain ⟨_, _, h⟩ := abs_integral_norm_add_rpow_sub_exp_sub_quadratic_le hp hη
    hX.aestronglyMeasurable (hX.integrable_norm_pow (by decide)) h6 he
  refine h.trans ?_
  have hD := (Real.sqrt_nonneg _).trans hele
  calc
    _ ≤ 2 * p ^ 2 * (B * δ ^ (3 / 2 : ℝ)) * D := by gcongr
    _ = _ := by ring

/-- Equation (4.39). Both moments are bounded above by one plus a linear error in the scale of the
perturbation. -/
theorem max_integral_norm_add_rpow_integral_exp_le_scale
    (hp : 0 ≤ p) (hη : ‖η‖ = 1) (hX : MemLp X 2 μ)
    (he : Integrable (fun ω ↦ Real.exp (2 * p * ‖X ω‖)) μ)
    (h2le : Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ) ≤ A * Real.sqrt δ)
    (hele : Real.sqrt (∫ ω, Real.exp (2 * p * ‖X ω‖) ∂μ) ≤ D) :
    Integrable (fun ω ↦ ‖η + X ω‖ ^ p) μ ∧
    Integrable (fun ω ↦ Real.exp (p * ⟪η, X ω⟫_ℝ)) μ ∧
    max (∫ ω, ‖η + X ω‖ ^ p ∂μ) (∫ ω, Real.exp (p * ⟪η, X ω⟫_ℝ) ∂μ) ≤
      1 + (A * D) * p * Real.sqrt δ := by
  obtain ⟨hn, hj, h⟩ := max_integral_norm_add_rpow_integral_exp_le hp hη hX he
  refine ⟨hn, hj, h.trans ?_⟩
  have hA := (Real.sqrt_nonneg _).trans h2le
  have hD := (Real.sqrt_nonneg _).trans hele
  calc
    _ ≤ 1 + p * (A * Real.sqrt δ) * D := by gcongr
    _ = _ := by ring

omit [IsProbabilityMeasure μ] in
private theorem abs_integral_norm_sq_sub_two_inner_sq_le
    (hη : ‖η‖ = 1) (hX : MemLp X 2 μ) :
    |∫ ω, ‖X ω‖ ^ 2 - 2 * ⟪η, X ω⟫_ℝ ^ 2 ∂μ| ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hX.integrable_norm_pow (by decide))
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_le]
  have hi : |⟪η, X ω⟫_ℝ| ≤ ‖X ω‖ := by
    simpa only [hη, one_mul] using abs_real_inner_le_norm η (X ω)
  have hi₂ : ⟪η, X ω⟫_ℝ ^ 2 ≤ ‖X ω‖ ^ 2 := by
    rw [← sq_abs ⟪η, X ω⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  constructor <;> nlinarith only [hi₂, sq_nonneg ⟪η, X ω⟫_ℝ]

/-- Equation (4.40). The norm and exponential moments differ by at most a quadratic error in the
perturbation scale when the scaled order is at most one. -/
theorem abs_integral_norm_add_rpow_sub_exp_le_scale
    (hp : 2 ≤ p) (hη : ‖η‖ = 1) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hsmall : p * Real.sqrt δ ≤ 1)
    (hX : MemLp X 2 μ) (h6 : Integrable (fun ω ↦ ‖X ω‖ ^ 6) μ)
    (he : Integrable (fun ω ↦ Real.exp (2 * p * ‖X ω‖)) μ)
    (h2le : Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ) ≤ A * Real.sqrt δ)
    (h6le : Real.sqrt (∫ ω, ‖X ω‖ ^ 6 ∂μ) ≤ B * δ ^ (3 / 2 : ℝ))
    (hele : Real.sqrt (∫ ω, Real.exp (2 * p * ‖X ω‖) ∂μ) ≤ D) :
    |(∫ ω, ‖η + X ω‖ ^ p ∂μ) - (∫ ω, Real.exp (p * ⟪η, X ω⟫_ℝ) ∂μ)| ≤
        (A ^ 2 / 2 + 2 * B * D) * p * δ := by
  let a := (∫ ω, ‖η + X ω‖ ^ p ∂μ) - (∫ ω, Real.exp (p * ⟪η, X ω⟫_ℝ) ∂μ)
  let q := ∫ ω, ‖X ω‖ ^ 2 - 2 * ⟪η, X ω⟫_ℝ ^ 2 ∂μ
  have hp0 : 0 ≤ p := by linarith
  have hD : 0 ≤ D := (Real.sqrt_nonneg _).trans hele
  have h2 : (∫ ω, ‖X ω‖ ^ 2 ∂μ) ≤ A ^ 2 * δ := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2le 2
    rwa [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _)),
      Real.sq_sqrt hδ] at h
  have hq : |q| ≤ A ^ 2 * δ := (abs_integral_norm_sq_sub_two_inner_sq_le hη hX).trans h2
  have hc := abs_integral_norm_add_rpow_sub_exp_sub_quadratic_le_scale
    hp hη hδ hB hX h6 he h6le hele
  have hδr : δ ^ (3 / 2 : ℝ) = Real.sqrt δ * δ := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' hδ (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hs : (2 * B * D) * p ^ 2 * δ ^ (3 / 2 : ℝ) ≤ (2 * B * D) * p * δ := by
    rw [hδr]
    calc
      _ = ((2 * B * D) * p * δ) * (p * Real.sqrt δ) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall
  change |a| ≤ _
  rw [show a = (a - p / 2 * q) + p / 2 * q by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p / 2)]
  calc
    _ ≤ (2 * B * D) * p * δ + (p / 2) * (A ^ 2 * δ) :=
      add_le_add (hc.trans hs) (mul_le_mul_of_nonneg_left hq (by positivity))
    _ = _ := by ring

variable [CompleteSpace E]

/-- Equation (4.41). The difference of the logarithms of the two moments equals the difference of
the moments up to a cubic error in the perturbation scale. -/
theorem abs_log_integral_norm_add_rpow_sub_log_integral_exp_sub_moment_le_scale
    (hp : 2 ≤ p) (hη : ‖η‖ = 1) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsmall : p * Real.sqrt δ ≤ 1)
    (hX : MemLp X 2 μ) (hc : ∫ ω, X ω ∂μ = 0)
    (h6 : Integrable (fun ω ↦ ‖X ω‖ ^ 6) μ)
    (he : Integrable (fun ω ↦ Real.exp (2 * p * ‖X ω‖)) μ)
    (h2le : Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ) ≤ A * Real.sqrt δ)
    (h6le : Real.sqrt (∫ ω, ‖X ω‖ ^ 6 ∂μ) ≤ B * δ ^ (3 / 2 : ℝ))
    (hele : Real.sqrt (∫ ω, Real.exp (2 * p * ‖X ω‖) ∂μ) ≤ D) :
    |Real.log (∫ ω, ‖η + X ω‖ ^ p ∂μ) -
      Real.log (∫ ω, Real.exp (p * ⟪η, X ω⟫_ℝ) ∂μ) -
      ((∫ ω, ‖η + X ω‖ ^ p ∂μ) - (∫ ω, Real.exp (p * ⟪η, X ω⟫_ℝ) ∂μ))| ≤
        (A * D * (A ^ 2 / 2 + 2 * B * D)) * p ^ 2 * δ ^ (3 / 2 : ℝ) := by
  let a := ∫ ω, ‖η + X ω‖ ^ p ∂μ
  let b := ∫ ω, Real.exp (p * ⟪η, X ω⟫_ℝ) ∂μ
  have hp0 : 0 ≤ p := by linarith
  have hD : 0 ≤ D := (Real.sqrt_nonneg _).trans hele
  obtain ⟨ha, hb, hu⟩ := max_integral_norm_add_rpow_integral_exp_le_scale hp0 hη hX he h2le hele
  obtain ⟨ha₁, hb₁⟩ := one_le_integral_norm_add_rpow_and_exp (by linarith) hη
    (hX.integrable (by norm_num)) hc ha hb
  have hd := abs_integral_norm_add_rpow_sub_exp_le_scale hp hη hδ hB hsmall hX h6 he h2le h6le hele
  have hs : max a b - 1 ≤ A * D * p * Real.sqrt δ := by
    change max a b ≤ _ at hu
    linarith only [hu]
  change |Real.log a - Real.log b - (a - b)| ≤ _
  refine (abs_log_sub_log_sub_sub_le ha₁ hb₁).trans ?_
  calc
    _ ≤ (A * D * p * Real.sqrt δ) * ((A ^ 2 / 2 + 2 * B * D) * p * δ) :=
      mul_le_mul hs hd (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' hδ (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring

end AZCondensed.Fresh.Multiplier
