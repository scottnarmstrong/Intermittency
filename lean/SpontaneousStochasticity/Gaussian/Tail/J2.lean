module

public import SpontaneousStochasticity.Frozen.Defs.Gaussian.GaussianShellLaw
public import SpontaneousStochasticity.Gaussian.Tail.ObservableBound
public import Algsuperdiff.Frozen.Assumptions.ShellLawJ2
import SpontaneousStochasticity.Gaussian.Tail.Moment
import SpontaneousStochasticity.Gaussian.Law.Characterization
import SpontaneousStochasticity.Gaussian.Sequence.Law
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The strict J2 tail for Gaussian shells

For an explicit small amplitude, Markov's inequality for the exponential sheet
energy absorbs its moment prefactor at every threshold at least one.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ} {a : ℝ} {psi : Vec d → ℝ}

/-- The logarithm of the exponential-moment upper bound. -/
@[expose] noncomputable def gaussianTailLogMoment (d : ℕ) : ℝ :=
  (d : ℝ) ^ 2 / 2 * Real.log 2

private theorem gaussianTailLogMoment_nonneg (d : ℕ) : 0 ≤ gaussianTailLogMoment d := by
  unfold gaussianTailLogMoment
  positivity

/-- An explicit amplitude threshold for J2, independent of the scaling exponent. -/
@[expose] noncomputable def gaussianAmplitudeThreshold (d : ℕ) (psi : Vec d → ℝ) : ℝ :=
  Real.sqrt (gaussianSheetEnergyRate d /
    (gaussianTailProfileConstant d psi ^ 2 * (1 + gaussianTailLogMoment d)))

theorem gaussianAmplitudeThreshold_pos (_hpsi : IsShellProfile d psi) :
    0 < gaussianAmplitudeThreshold d psi := by
  unfold gaussianAmplitudeThreshold
  exact Real.sqrt_pos.2 (div_pos (gaussianSheetEnergyRate_pos d)
    (mul_pos (pow_pos (gaussianTailProfileConstant_pos d psi) 2)
      (by linarith only [gaussianTailLogMoment_nonneg d])))

private theorem amplitude_sq_le_rate (ha : 0 < a) (ha0 : a ≤ gaussianAmplitudeThreshold d psi) :
    (1 + gaussianTailLogMoment d) * (a * gaussianTailProfileConstant d psi) ^ 2 ≤
      gaussianSheetEnergyRate d := by
  let C := gaussianTailProfileConstant d psi
  let L := gaussianTailLogMoment d
  let θ := gaussianSheetEnergyRate d
  have hD : 0 < C ^ 2 * (1 + L) :=
    mul_pos (pow_pos (gaussianTailProfileConstant_pos d psi) 2)
      (by linarith only [gaussianTailLogMoment_nonneg d])
  have ha' : a ^ 2 ≤ θ / (C ^ 2 * (1 + L)) := by
    have hh := pow_le_pow_left₀ ha.le ha0 2
    exact hh.trans_eq (Real.sq_sqrt (div_nonneg (gaussianSheetEnergyRate_pos d).le hD.le))
  calc
    _ = a ^ 2 * (C ^ 2 * (1 + L)) := by
      change (1 + L) * (a * C) ^ 2 = _
      ring
    _ ≤ θ := (le_div_iff₀ hD).1 ha'

private theorem tail_log_bound {L B θ Y t : ℝ} (hL : 0 ≤ L)
    (hY : 0 ≤ Y) (ht : 1 ≤ t) (htY : t ≤ B * Real.sqrt Y) (hθ : (1 + L) * B ^ 2 ≤ θ) :
    t ^ 2 + L ≤ θ * Y := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have ht2 : 1 ≤ t ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one ht 2
  have hsq := pow_le_pow_left₀ ht0 htY 2
  rw [mul_pow, Real.sq_sqrt hY] at hsq
  calc
    t ^ 2 + L ≤ t ^ 2 + L * t ^ 2 :=
      add_le_add_right (le_mul_of_one_le_right hL ht2) _
    _ = (1 + L) * t ^ 2 := by ring
    _ ≤ (1 + L) * (B ^ 2 * Y) :=
      mul_le_mul_of_nonneg_left hsq (by linarith only [hL])
    _ = ((1 + L) * B ^ 2) * Y := (mul_assoc _ _ _).symm
    _ ≤ θ * Y := mul_le_mul_of_nonneg_right hθ hY

private theorem gaussian_zeroShellField_tail (hpsi : IsShellProfile d psi)
    (ha : 0 < a) (ha0 : a ≤ gaussianAmplitudeThreshold d psi) (t : ℝ) (ht : 1 ≤ t) :
    noiseLaw (GaussianNoiseIndex d)
      {ω | t < ShellField.j2Observable d (gaussianZeroShellField d a psi ω)} ≤
        ENNReal.ofReal (Real.exp (-(t ^ 2))) := by
  let μ := noiseLaw (GaussianNoiseIndex d)
  let L := gaussianTailLogMoment d
  let f (ω : GaussianNoiseIndex d → ℝ) :=
    ENNReal.ofReal (Real.exp (gaussianSheetEnergyRate d * gaussianSheetEnergy d ω))
  let ε := ENNReal.ofReal (Real.exp (t ^ 2 + L))
  have hf : Measurable f := (measurable_const.mul (measurable_gaussianSheetEnergy d)).exp.ennreal_ofReal
  have hε : ε ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hε' : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hM : (∫⁻ ω, f ω ∂μ) ≤ ENNReal.ofReal (Real.exp L) := by
    have he : (2 : ℝ) ^ ((d : ℝ) ^ 2 / 2) = Real.exp L := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact congrArg Real.exp (mul_comm _ _)
    exact (lintegral_exp_sheetNorm_le d).trans_eq (congrArg ENNReal.ofReal he)
  calc
    _ ≤ μ {ω | ε ≤ f ω} := by
      apply measure_mono_ae
      filter_upwards [ae_mem_gaussianSheetGood d] with ω hω htail
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      exact tail_log_bound (gaussianTailLogMoment_nonneg d)
        (gaussianSheetEnergy_nonneg d ω) ht
        (htail.le.trans (j2Observable_le_sheetNorm hpsi ha.le hω))
        (amplitude_sq_le_rate ha ha0)
    _ ≤ (∫⁻ ω, f ω ∂μ) / ε := meas_ge_le_lintegral_div hf.aemeasurable hε hε'
    _ ≤ ENNReal.ofReal (Real.exp L) / ε := ENNReal.div_le_div_right hM _
    _ = _ := by
      have he : ENNReal.ofReal (Real.exp L) = ENNReal.ofReal (Real.exp (-(t ^ 2))) * ε := by
        change ENNReal.ofReal (Real.exp L) =
          ENNReal.ofReal (Real.exp (-(t ^ 2))) * ENNReal.ofReal (Real.exp (t ^ 2 + L))
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel_left]
      rw [he, ENNReal.mul_div_cancel_right hε hε']

/-- The Gaussian shell law has the strict J2 tail below the explicit amplitude threshold. -/
theorem shellLawJ2_gaussianShellLaw (hpsi : IsShellProfile d psi) (ha : 0 < a)
    (ha0 : a ≤ gaussianAmplitudeThreshold d psi) (gamma : ℝ) :
    ShellLawJ2 d (gaussianShellLaw d gamma a psi) := by
  constructor
  intro t ht
  let P := gaussianShellLaw d gamma a psi
  let T : Set (ShellField d) := {j | t < ShellField.j2Observable d j}
  have hT : MeasurableSet T :=
    measurableSet_lt measurable_const (ShellField.j2Observable_measurable d)
  have hzero : ShellField.zeroShellLaw P = gaussianZeroShellLaw d a psi :=
    zeroShellLaw_shellSequenceLawOf gamma (gaussianZeroShellLaw d a psi)
  calc
    _ = (ShellField.zeroShellLaw P).toMeasure T :=
      (P.map_apply' ShellField.measurable_zeroShellMap.aemeasurable hT).symm
    _ = (gaussianZeroShellLaw d a psi).toMeasure T := congrArg (fun Q => Q.toMeasure T) hzero
    _ = noiseLaw (GaussianNoiseIndex d)
        {ω | t < ShellField.j2Observable d (gaussianZeroShellField d a psi ω)} := by
      rw [gaussianZeroShellLaw_eq_map hpsi a]
      exact ProbabilityMeasure.map_apply' _
        (measurable_gaussianZeroShellField d a psi).aemeasurable hT
    _ ≤ _ := gaussian_zeroShellField_tail hpsi ha ha0 t ht

end SpontaneousStochasticity.Gaussian
