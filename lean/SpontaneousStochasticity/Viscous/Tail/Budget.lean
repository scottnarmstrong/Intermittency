module

public import SpontaneousStochasticity.Viscous.Tail.Profile
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Cubic layer-cake budget and cutoff growth

The cube-root exponential has a finite cubic moment on the positive half-line.
The fourth power of the logarithmic cutoff grows at most as the square root
of the shift, giving time exponent three halves.

Adapted from the Superdiffusion library: `Algsuperdiff/Section5/Field/UniformExhaustionBudget.lean`
-/

public section

namespace SpontaneousStochasticity.Viscous

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The cubic layer-cake budget for the common upper branch of the profile. -/
@[expose] def viscousTailBudget (C : ℝ) : ℝ :=
  (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
    (C * Real.exp (-(s ^ (1 / 3 : ℝ))) * s ^ 3)).toReal

theorem viscousTailBudget_nonneg (C : ℝ) : 0 ≤ viscousTailBudget C :=
  ENNReal.toReal_nonneg

private theorem cubic_envelope_integrable (C : ℝ) :
    IntegrableOn (fun s : ℝ ↦ C * Real.exp (-(s ^ (1 / 3 : ℝ))) * s ^ 3)
      (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := (3 : ℝ)) (p := (1 / 3 : ℝ)) (b := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hC : IntegrableOn (fun s : ℝ ↦ C * (s ^ (3 : ℝ) *
      Real.exp (-1 * s ^ (1 / 3 : ℝ)))) (Ioi 0) := h.const_mul C
  refine hC.congr_fun ?_ measurableSet_Ioi
  intro s _
  change C * (s ^ (3 : ℝ) * Real.exp (-1 * s ^ (1 / 3 : ℝ))) =
    C * Real.exp (-(s ^ (1 / 3 : ℝ))) * s ^ (3 : ℕ)
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_one_mul]
  ring

theorem viscousTail_integral_le {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (lam : ℝ) :
    ∫⁻ s in Ioi (viscousTailCutoff B lam),
      ENNReal.ofReal (viscousTailProfile B C lam s * s ^ 3) ≤
      ENNReal.ofReal (viscousTailBudget C) := by
  have hcut := viscousTailCutoff_nonneg hB lam
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s : ℝ ↦ C * Real.exp (-(s ^ (1 / 3 : ℝ))) * s ^ 3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (pow_nonneg hs.le _)
  have hI := cubic_envelope_integrable C
  have hfinite := (lintegral_ofReal_ne_top_iff_integrable hI.aestronglyMeasurable hnonneg).2 hI
  calc
    _ = ∫⁻ s in Ioi (viscousTailCutoff B lam),
        ENNReal.ofReal (C * Real.exp (-(s ^ (1 / 3 : ℝ))) * s ^ 3) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have hs' : viscousTailCutoff B lam < s := hs
      change ENNReal.ofReal (viscousTailProfile B C lam s * s ^ 3) =
        ENNReal.ofReal (C * Real.exp (-(s ^ (1 / 3 : ℝ))) * s ^ 3)
      rw [viscousTailProfile, ite_eq_right hs'.not_ge, max_eq_left (hcut.trans hs'.le)]
    _ ≤ ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (C * Real.exp (-(s ^ (1 / 3 : ℝ))) * s ^ 3) :=
      lintegral_mono_set (Ioi_subset_Ioi hcut)
    _ = _ := (ENNReal.ofReal_toReal hfinite).symm

theorem viscousTailCutoff_pow_le {B lam : ℝ} (hB : 0 ≤ B) (hlam : 1 ≤ lam) :
    viscousTailCutoff B lam ^ 4 ≤ (25 * B) ^ 12 * lam ^ (2 - (3 / 2 : ℝ)) := by
  have hlam0 := zero_le_one.trans hlam
  have hlog := Real.log_le_rpow_div hlam0 (show (0 : ℝ) < 1 / 24 by norm_num)
  have hp := Real.one_le_rpow hlam (show (0 : ℝ) ≤ 1 / 24 by norm_num)
  have hw : 1 + Real.log lam ≤ 25 * lam ^ (1 / 24 : ℝ) := by
    linarith only [hlog, hp]
  have hw0 : 0 ≤ 1 + Real.log lam := by linarith only [Real.log_nonneg hlam]
  have hmul : B * (1 + Real.log lam) ≤ (25 * B) * lam ^ (1 / 24 : ℝ) := by
    rw [mul_comm (25 : ℝ) B, mul_assoc]
    exact mul_le_mul_of_nonneg_left hw hB
  have hpow := pow_le_pow_left₀ (mul_nonneg hB hw0) hmul 12
  unfold viscousTailCutoff
  rw [max_eq_left hlam, ← pow_mul]
  norm_num only [show (3 : ℕ) * 4 = 12 by decide]
  refine hpow.trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hlam0]
  norm_num

end

end SpontaneousStochasticity.Viscous
