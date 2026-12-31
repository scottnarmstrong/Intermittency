module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Real norm moment interpolation

The deterministic identities relating the real power of a perturbed unit vector
to its exponential approximation.
-/

public section

open scoped InnerProductSpace
open MeasureTheory

namespace AZCondensed.Fresh.RealMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equation (4.36). Interpolate a real norm moment and its exponential approximation. The
derivative formula is valid even when the interpolated vector vanishes. -/
theorem norm_add_rpow_sub_exp_eq_integral {p : ℝ} (hp : 2 ≤ p) {η : E}
    (hη : ‖η‖ = 1) (X : E) :
    ‖η + X‖ ^ p - Real.exp (p * ⟪η, X⟫_ℝ) =
      p * ∫ t in (0 : ℝ)..1, t * Real.exp (p * (1 - t) * ⟪η, X⟫_ℝ) *
        ‖η + t • X‖ ^ (p - 2) *
        (‖X‖ ^ 2 - 2 * ⟪η, X⟫_ℝ ^ 2 - t * ⟪η, X⟫_ℝ * ‖X‖ ^ 2) := by
  let a := ⟪η, X⟫_ℝ
  let F (t : ℝ) := Real.exp (p * (1 - t) * a) * ‖η + t • X‖ ^ p
  let g (t : ℝ) := t * Real.exp (p * (1 - t) * a) * ‖η + t • X‖ ^ (p - 2) *
    (‖X‖ ^ 2 - 2 * a ^ 2 - t * a * ‖X‖ ^ 2)
  have hd (t : ℝ) : HasDerivAt F (p * g t) t := by
    have hline : HasDerivAt (fun s : ℝ => η + s • X) X t := by
      simpa using ((hasDerivAt_id t).smul_const X).const_add η
    have hnorm := (hasFDerivAt_norm_rpow (η + t • X) (p := p) (by linarith)).comp_hasDerivAt t hline
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (p * (1 - s) * a))
        (Real.exp (p * (1 - t) * a) * (-p * a)) t := by
      refine ((((hasDerivAt_id t).const_sub 1).const_mul p).mul_const a).exp.congr_deriv ?_
      dsimp
      ring
    refine (hexp.mul hnorm).congr_deriv ?_
    simp only [Function.comp_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hs : ‖η + t • X‖ ^ p = ‖η + t • X‖ ^ (p - 2) *
        (1 + 2 * t * a + t ^ 2 * ‖X‖ ^ 2) := by
      nth_rw 1 [show p = p - 2 + 2 by ring]
      rw [Real.rpow_add_of_nonneg (norm_nonneg _)
        (sub_nonneg.mpr hp) (by norm_num), Real.rpow_two, norm_add_sq_real,
        hη, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hs]
    dsimp [g, a]
    ring
  have hc : Continuous g := by
    dsimp [g]
    have hn : Continuous (fun t : ℝ => ‖η + t • X‖ ^ (p - 2)) :=
      (Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp (by fun_prop)
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((hc.const_mul p).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h
  simpa [F, g, a, hη] using h.symm

/-- Equation (4.37). The interpolation factor differs from one by at most `p * ‖X‖ * exp (p * ‖X‖)`. -/
theorem abs_exp_mul_norm_rpow_sub_one_le {p : ℝ} (hp : 2 ≤ p) {η : E}
    (hη : ‖η‖ = 1) (X : E) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |Real.exp (p * (1 - t) * ⟪η, X⟫_ℝ) * ‖η + t • X‖ ^ (p - 2) - 1|
      ≤ p * ‖X‖ * Real.exp (p * ‖X‖) := by
  have hp0 : 0 ≤ p := by linarith
  have hq : 0 ≤ p - 2 := by linarith
  let u := t * ‖X‖
  let v := p * (1 - t) * ‖X‖
  let s := p * (1 - t) * ⟪η, X⟫_ℝ
  let B := ‖η + t • X‖ ^ (p - 2)
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hsum : v + p * u = p * ‖X‖ := by dsimp [v, u]; ring
  have hs : |s| ≤ v := by
    dsimp [s, v]
    rw [abs_mul, abs_of_nonneg (mul_nonneg hp0 (sub_nonneg.mpr ht'))]
    have h := abs_real_inner_le_norm η X
    rw [hη, one_mul] at h
    gcongr
  have hnorm : 1 - u ≤ ‖η + t • X‖ ∧ ‖η + t • X‖ ≤ 1 + u := by
    have h1 := norm_add_le η (t • X)
    have h2 := norm_sub_norm_le η (-t • X)
    rw [hη, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at h1
    rw [hη, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht,
      neg_smul, sub_neg_eq_add] at h2
    exact ⟨h2, h1⟩
  have hBl : 1 - p * u ≤ B := by
    by_cases h : u ≤ 1
    · have h₁ : 1 + p * (-u) ≤ (1 + -u) ^ p :=
        one_add_mul_self_le_rpow_one_add (by linarith) (by linarith)
      calc
        1 - p * u = 1 + p * (-u) := by ring
        _ ≤ (1 + -u) ^ p := h₁
        _ ≤ (1 + -u) ^ (p - 2) :=
          Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) hq (by linarith)
        _ ≤ B := Real.rpow_le_rpow (by linarith) (by linarith [hnorm.1]) hq
    · have : 1 ≤ p * u := by nlinarith
      exact (sub_nonpos.mpr this).trans (Real.rpow_nonneg (norm_nonneg _) _)
  have hBu : B ≤ Real.exp (p * u) := by
    calc
      B ≤ (1 + u) ^ (p - 2) := Real.rpow_le_rpow (norm_nonneg _) hnorm.2 hq
      _ ≤ Real.exp u ^ (p - 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp u]) hq
      _ ≤ Real.exp (p * u) := by
        rw [← Real.exp_mul, Real.exp_le_exp]
        nlinarith
  have hB0 : 0 ≤ B := Real.rpow_nonneg (norm_nonneg _) _
  have hupper : Real.exp s * B ≤ Real.exp (p * ‖X‖) := by
    rw [← hsum, Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp hs).2) hBu hB0 (Real.exp_nonneg _)
  have hlower : 1 - p * ‖X‖ ≤ Real.exp s * B := by
    have he : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc
      1 - p * ‖X‖ = 1 - v - p * u := by rw [← hsum]; ring
      _ ≤ Real.exp (-v) - p * u * Real.exp (-v) := by
        have h := Real.add_one_le_exp (-v)
        have h' := mul_le_mul_of_nonneg_left he (mul_nonneg hp0 hu)
        rw [mul_one] at h'
        linarith
      _ = Real.exp (-v) * (1 - p * u) := by ring
      _ ≤ Real.exp (-v) * B := mul_le_mul_of_nonneg_left hBl (Real.exp_nonneg _)
      _ ≤ Real.exp s * B := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (abs_le.mp hs).1) hB0
  change |Real.exp s * B - 1| ≤ _
  rw [abs_le]
  have hw : 0 ≤ p * ‖X‖ := by positivity
  have he : 1 ≤ Real.exp (p * ‖X‖) := Real.one_le_exp hw
  have hdiff : Real.exp (p * ‖X‖) - 1 ≤ p * ‖X‖ * Real.exp (p * ‖X‖) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(p * ‖X‖)))
      (Real.exp_nonneg (p * ‖X‖))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  constructor
  · have h := mul_le_mul_of_nonneg_left he hw
    linarith
  · linarith

end AZCondensed.Fresh.RealMoment
