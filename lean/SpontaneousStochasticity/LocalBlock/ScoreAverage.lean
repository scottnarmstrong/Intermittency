module

public import SpontaneousStochasticity.Pairing.Law
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The full-carrier average of fine pairing scores -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The score average `Y_z` in `sections/05-contraction.tex:488`, for the
finite set of fine centers entering the given group. Every score uses its
original lower-shell version on the whole sample space. -/
@[expose] noncomputable def localBlock_scoreAverage (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (m : ℤ) (ν : {v : ℝ // 0 < v}) (S : Finset (Vec d))
    (ω : ShellSequence d) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ y ∈ S, (Pairing.localPairingRandomScore hP Creg m ν y ω).toReal

/-- If the fine windows fit inside the parent window, the average is
measurable in the parent's lower-shell sigma algebra on the full carrier. -/
theorem localBlock_scoreAverage_measurable (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt gamma)
    (hβ : Creg * Real.sqrt gamma < 1 / 2) (m : ℤ)
    (ν : {v : ℝ // 0 < v}) (S : Finset (Vec d)) (U : Set (Vec d))
    (hU : ∀ y ∈ S, openCube y ((3 : ℝ) ^ (m + 1)) ⊆ U) :
    @Measurable _ ℝ (Shell.lowerSigma m U) _
      (localBlock_scoreAverage hP Creg m ν S) := by
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m U
  refine measurable_const.mul (Finset.measurable_fun_sum S ?_)
  intro y hy
  exact ((Pairing.measurable_localPairingRandomScore hP Creg hβ₀ hβ m ν y).mono
    (Shell.restrictionSigma_mono le_rfl (hU y hy)) le_rfl).ennreal_toReal

private theorem localBlock_score_eLpNorm (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt gamma)
    (hβ : Creg * Real.sqrt gamma < 1 / 2) (m : ℤ)
    (ν : {v : ℝ // 0 < v}) (y : Vec d) :
    eLpNorm (fun ω => (Pairing.localPairingRandomScore hP Creg m ν y ω).toReal)
      4 P.toMeasure = Pairing.localPairingFourthMoment hP Creg m ν := by
  have hm := (Pairing.measurable_localPairingRandomScore hP Creg hβ₀ hβ m ν y).mono
    (Shell.restrictionSigma_le_ambient _ _) le_rfl
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hm.ennreal_toReal.aestronglyMeasurable]
  have hnorm (ω : ShellSequence d) :
      ‖(Pairing.localPairingRandomScore hP Creg m ν y ω).toReal‖ₑ =
        Pairing.localPairingRandomScore hP Creg m ν y ω := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Pairing.localPairingRandomScore_lt_top hP Creg hβ₀ hβ m ν y ω).ne]
  simp_rw [hnorm]
  norm_num only [ENNReal.toReal_ofNat]
  simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat] using
    Pairing.localPairingRandomScore_fourthMoment_eq hP Creg m ν y

/-- Minkowski's inequality bounds the fourth norm of a group average by
the common fourth norm of the fine pairing scores. -/
theorem localBlock_scoreAverage_eLpNorm (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt gamma)
    (hβ : Creg * Real.sqrt gamma < 1 / 2) (m : ℤ)
    (ν : {v : ℝ // 0 < v}) (S : Finset (Vec d)) :
    eLpNorm (localBlock_scoreAverage hP Creg m ν S) 4 P.toMeasure ≤
      Pairing.localPairingFourthMoment hP Creg m ν := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hzero : localBlock_scoreAverage hP Creg m ν (∅ : Finset (Vec d)) = 0 := by
      funext ω
      simp [localBlock_scoreAverage]
    rw [hzero, eLpNorm_zero]
    exact bot_le
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  let f (y : Vec d) (ω : ShellSequence d) :=
    (Pairing.localPairingRandomScore hP Creg m ν y ω).toReal
  let rho := Pairing.localPairingFourthMoment hP Creg m ν
  have hf : localBlock_scoreAverage hP Creg m ν S =
      ((S.card : ℝ)⁻¹) • (∑ y ∈ S, f y) := by
    funext ω
    rw [Pi.smul_apply, Finset.sum_apply]
    rfl
  have hsum : eLpNorm (∑ y ∈ S, f y) 4 P.toMeasure ≤ (S.card : ℝ≥0∞) * rho := by
    refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans_eq ?_
    have he (y : Vec d) : eLpNorm (f y) 4 P.toMeasure = rho :=
      localBlock_score_eLpNorm hP Creg hβ₀ hβ m ν y
    simp only [he, Finset.sum_const, nsmul_eq_mul]
  rw [hf, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ENNReal.ofReal ((S.card : ℝ)⁻¹) * ((S.card : ℝ≥0∞) * rho) := mul_le_mul_right hsum _
    _ = rho := by
      rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ hn.ne', ENNReal.ofReal_one, one_mul]

end SpontaneousStochasticity.LocalBlock
