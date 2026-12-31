module

public import AnomalousScaling.Common.SubGaussian.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The sub-Gaussian norm and moments

AZ, Lemma 5.8(a): `‖X‖_{ψ₂}` is comparable to `sup_{q ≥ 1} q^{-1/2} E[|X|^q]^{1/q}`, with
absolute constants (Vershynin, Proposition 2.5.2). Here `E[|X|^q]^{1/q}` is `eLpNorm' X q μ`.
-/

public section

open MeasureTheory
open scoped ENNReal Nat

namespace AnomalousScaling.SubGaussian

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  {X : Ω → E}

/-- Control of the even moments gives an admissible scale. -/
theorem lintegral_exp_sq_le_two_of_even_moments [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) {t : ℝ} (ht : 0 < t)
    (h : ∀ n : ℕ, n ≠ 0 → ∫⁻ ω, ENNReal.ofReal ((‖X ω‖ ^ 2) ^ n) ∂μ
      ≤ ENNReal.ofReal (n ! * (t ^ 2 / 2) ^ n)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / t ^ 2)) ∂μ ≤ 2 := by
  have := hX.norm.aemeasurable
  have hs (ω : Ω) : ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / t ^ 2))
      = ∑' n : ℕ, ENNReal.ofReal ((n ! * t ^ (2 * n))⁻¹)
          * ENNReal.ofReal ((‖X ω‖ ^ 2) ^ n) := by
    have he : HasSum (fun n : ℕ => (‖X ω‖ ^ 2 / t ^ 2) ^ n / (n ! : ℝ))
        (Real.exp (‖X ω‖ ^ 2 / t ^ 2)) := by
      simpa only [← Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (‖X ω‖ ^ 2 / t ^ 2)
    rw [← he.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) he.summable]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.ofReal_mul (by positivity), div_pow, ← pow_mul t, div_div,
      mul_comm (t ^ (2 * n)), div_eq_inv_mul]
  rw [lintegral_congr hs, lintegral_tsum fun n => by fun_prop, ← ENNReal.tsum_geometric_two]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine (mul_le_mul_right (h n hn) _).trans_eq ?_
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_mul (by positivity), h2, ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [div_pow, ← pow_mul t, inv_pow]
  field_simp

/-- A real moment is controlled by the square exponential moment at the same scale. -/
private theorem norm_rpow_le_exp_sq {r t q : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (hq : 0 < q) :
    r ^ q ≤ (t * √(q / 2)) ^ q * Real.exp (r ^ 2 / t ^ 2) := by
  have hs : 0 < √(q / 2) := Real.sqrt_pos.2 (by positivity)
  set z := r / (t * √(q / 2)) with hz
  have hz0 : 0 ≤ z := by positivity
  have h1 : z ≤ Real.exp (z ^ 2 / 2) :=
    (show z ≤ z ^ 2 / 2 + 1 by nlinarith [sq_nonneg (z - 1)]).trans (Real.add_one_le_exp _)
  have h2 := Real.rpow_le_rpow hz0 h1 hq.le
  have h3 : z ^ 2 / 2 * q = r ^ 2 / t ^ 2 := by
    rw [hz, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [← Real.exp_mul, h3] at h2
  have h4 : r = t * √(q / 2) * z := by rw [hz]; field_simp
  conv_lhs => rw [h4, Real.mul_rpow (by positivity) hz0]
  gcongr

/-- Moment bound at an admissible scale. -/
private theorem eLpNorm'_le_of_lintegral_exp_sq_le {t q : ℝ} (ht : 0 < t) (hq : 1 ≤ q)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / t ^ 2)) ∂μ ≤ 2) :
    eLpNorm' X q μ ≤ ENNReal.ofReal (2 * √q * t) := by
  have hq0 : 0 < q := one_pos.trans_le hq
  set A := t * √(q / 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 : ∫⁻ ω, ‖X ω‖ₑ ^ q ∂μ ≤ ENNReal.ofReal A ^ q * 2 := by
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal A ^ q *
            ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / t ^ 2)) ∂μ := by
          refine lintegral_mono fun ω => ?_
          dsimp only
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
            ENNReal.ofReal_rpow_of_nonneg hA0 hq0.le, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (norm_rpow_le_exp_sq (norm_nonneg _) ht hq0)
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)]
          gcongr
  have h2 : (2 : ℝ≥0∞) ^ (1 / q) ≤ 2 := by
    refine (ENNReal.rpow_le_rpow_of_exponent_le one_le_two ?_).trans_eq (ENNReal.rpow_one _)
    exact (div_le_one hq0).2 hq
  calc eLpNorm' X q μ ≤ (ENNReal.ofReal A ^ q * 2) ^ (1 / q) :=
        ENNReal.rpow_le_rpow h1 (by positivity)
    _ = ENNReal.ofReal A * 2 ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal A * 2 := by gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hA0]
        refine ENNReal.ofReal_le_ofReal ?_
        have : √(q / 2) ≤ √q := Real.sqrt_le_sqrt (by linarith)
        rw [hA]
        nlinarith [mul_le_mul_of_nonneg_left this ht.le]

/-- AZ, Lemma 5.8(a), the moments are bounded by the norm: `E[|X|^q]^{1/q} ≤ 2 √q ‖X‖_{ψ₂}`. -/
theorem eLpNorm'_le_psi2Norm {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm' X q μ ≤ ENNReal.ofReal (2 * √q) * psi2Norm X μ := by
  have hq0 : 0 < √q := Real.sqrt_pos.2 (one_pos.trans_le hq)
  exact le_ofReal_mul_of_forall_gt (by positivity) fun b hb h =>
    eLpNorm'_le_of_lintegral_exp_sq_le hb hq (lintegral_exp_sq_le_two_of_lt h)

/-- AZ, Lemma 5.8(a), the norm is bounded by the moments. -/
theorem psi2Norm_le_iSup_moments [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) :
    psi2Norm X μ ≤ 4 * ⨆ (q : ℝ) (_ : 1 ≤ q),
      ENNReal.ofReal (q ^ (-(1 / 2) : ℝ)) * eLpNorm' X q μ := by
  rw [← ENNReal.ofReal_ofNat 4]
  refine le_ofReal_mul_of_forall_gt four_pos fun L hL hSL => ?_
  refine psi2Norm_le_of_lintegral_le (by positivity)
    (lintegral_exp_sq_le_two_of_even_moments hX (by positivity) fun n hn => ?_)
  set q : ℝ := ((2 * n : ℕ) : ℝ) with hqdef
  have hq : 1 ≤ q := by rw [hqdef]; exact_mod_cast (by omega : 1 ≤ 2 * n)
  have hq0 : 0 < q := one_pos.trans_le hq
  have hsq : 0 < √q := Real.sqrt_pos.2 hq0
  have hrpow : q ^ (-(1 / 2) : ℝ) = (√q)⁻¹ := by rw [Real.rpow_neg hq0.le, Real.sqrt_eq_rpow]
  have h1 : eLpNorm' X q μ ≤ ENNReal.ofReal (√q * L) := by
    have h0 : ENNReal.ofReal (q ^ (-(1 / 2) : ℝ)) * eLpNorm' X q μ ≤ ENNReal.ofReal L :=
      le_trans (le_iSup₂ (f := fun (r : ℝ) (_ : 1 ≤ r) =>
        ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * eLpNorm' X r μ) q hq) hSL.le
    have h0' := mul_le_mul_right h0 (ENNReal.ofReal (√q))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hsq.le, ← ENNReal.ofReal_mul hsq.le, hrpow,
      mul_inv_cancel₀ hsq.ne', ENNReal.ofReal_one, one_mul] at h0'
  have h2 := ENNReal.rpow_le_rpow h1 hq0.le
  rw [eLpNorm'_eq_lintegral_enorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, hqdef,
    Real.rpow_natCast] at h2
  simp only [ENNReal.rpow_natCast] at h2
  refine le_of_eq_of_le (lintegral_congr fun ω => ?_) (h2.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [← pow_mul, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · have h3 : (n : ℝ) ^ n ≤ n ! * 4 ^ n := by
      have h4 := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
      rw [div_le_iff₀ (by positivity), ← Real.exp_one_pow, mul_comm] at h4
      exact h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg 1)
        (Real.exp_one_lt_three.le.trans (by norm_num)) n) (by positivity))
    rw [← hqdef, pow_mul, mul_pow, Real.sq_sqrt hq0.le, hqdef]
    push_cast
    calc (2 * (n : ℝ) * L ^ 2) ^ n = (n : ℝ) ^ n * (2 * L ^ 2) ^ n := by rw [← mul_pow]; ring
      _ ≤ (n ! * 4 ^ n) * (2 * L ^ 2) ^ n := by gcongr
      _ = n ! * ((4 * L) ^ 2 / 2) ^ n := by rw [mul_assoc, ← mul_pow]; ring

/-- `‖X‖_{ψ₂} = 0` if and only if `X = 0` almost everywhere. -/
theorem psi2Norm_eq_zero_iff [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) :
    psi2Norm X μ = 0 ↔ X =ᵐ[μ] 0 := by
  refine ⟨fun h => (eLpNorm'_eq_zero_iff one_pos hX).1 (le_antisymm ?_ zero_le),
    fun h => (psi2Norm_congr_ae h).trans psi2Norm_zero⟩
  exact (eLpNorm'_le_psi2Norm le_rfl).trans_eq (by rw [h, mul_zero])

end AnomalousScaling.SubGaussian
