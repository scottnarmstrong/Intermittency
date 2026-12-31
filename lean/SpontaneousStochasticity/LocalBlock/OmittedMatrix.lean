module

public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The omitted part of a truncated cell matrix -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory
open scoped ENNReal

/-- The order-16/3 moments of both Dirichlet pair sizes and the order-four
moment of the fine score give the exceptional probability to the power
3/8 in sections/05-contraction.tex:551. -/
theorem localBlock_omittedPairing_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P A B : Ω → ℝ≥0∞) (E : Set Ω)
    (hP : AEMeasurable P μ) (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hE : MeasurableSet E) :
    (∫⁻ ω, E.indicator (fun x => P x * A x * B x) ω ∂μ) ≤
      (∫⁻ ω, P ω ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) *
      (∫⁻ ω, A ω ^ (16 / 3 : ℝ) ∂μ) ^ (3 / 16 : ℝ) *
      (∫⁻ ω, B ω ^ (16 / 3 : ℝ) ∂μ) ^ (3 / 16 : ℝ) * (μ E) ^ (3 / 8 : ℝ) := by
  let I := E.indicator (fun _ : Ω => (1 : ℝ≥0∞))
  have hI : Measurable I := measurable_const.indicator hE
  have hIq (ω : Ω) (q : ℝ) (hq : 0 < q) : I ω ^ q = I ω := by
    by_cases hw : ω ∈ E
    · simp [I, hw]
    · simp [I, hw, ENNReal.zero_rpow_of_pos hq]
  have hIint : ∫⁻ ω, I ω ∂μ = μ E := by
    change (∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ) = _
    rw [lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hmul (ω : Ω) : E.indicator (fun x => P x * A x * B x) ω =
      P ω * ((A ω * B ω) * I ω) := by
    by_cases hw : ω ∈ E <;> simp [I, hw, mul_assoc]
  have h43 : (4 : ℝ).HolderConjugate (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hAB : AEMeasurable (fun ω => A ω * B ω) μ := hA.mul hB
  have h₁ := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h43 hP (hAB.mul hI.aemeasurable)
  rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num] at h₁
  have h₂ := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hAB.pow_const (4 / 3 : ℝ)) hI.aemeasurable
  have hstep (ω : Ω) : ((A ω * B ω) * I ω) ^ (4 / 3 : ℝ) =
      (A ω * B ω) ^ (4 / 3 : ℝ) * I ω := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hIq _ _ (by norm_num)]
  have hsqAB (ω : Ω) : ((A ω * B ω) ^ (4 / 3 : ℝ)) ^ (2 : ℝ) =
      (A ω * B ω) ^ (8 / 3 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have h₃ := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hA.pow_const (8 / 3 : ℝ)) (hB.pow_const (8 / 3 : ℝ))
  have hpAB (ω : Ω) : (A ω * B ω) ^ (8 / 3 : ℝ) =
      A ω ^ (8 / 3 : ℝ) * B ω ^ (8 / 3 : ℝ) :=
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have hcA (v : ℝ≥0∞) : (v ^ (8 / 3 : ℝ)) ^ (2 : ℝ) = v ^ (16 / 3 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, hcA] at h₃
  simp_rw [← hpAB] at h₃
  simp only [hsqAB, hIq _ _ two_pos, hIint] at h₂
  simp_rw [hmul]
  rw [mul_assoc, mul_assoc]
  refine h₁.trans (mul_le_mul_right ?_ _)
  simp only [Pi.mul_apply, hstep] at h₂ ⊢
  refine (ENNReal.rpow_le_rpow h₂ (by norm_num)).trans ?_
  have h₄ := ENNReal.rpow_le_rpow h₃ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine (ENNReal.rpow_le_rpow (mul_le_mul_left h₄ _) (by norm_num)).trans_eq ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_mul]
  norm_num [mul_assoc]

end SpontaneousStochasticity.LocalBlock
