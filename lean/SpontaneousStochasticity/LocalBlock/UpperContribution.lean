module

public import SpontaneousStochasticity.LocalBlock.HighEvent
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The exceptional contribution from the actual upper maximum -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open scoped ENNReal

private theorem localBlock_ofReal_pow_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ)
    (h₀ : ∀ ω, 0 ≤ f ω) (p : ℕ) (hp : 0 < p) :
    (∫⁻ ω, (ENNReal.ofReal (f ω)) ^ p ∂μ) ^ ((p : ℝ)⁻¹) = eLpNorm f p μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hp.ne') (by simp) hf]
  have hnorm (ω : Ω) : ‖f ω‖ₑ = ENNReal.ofReal (f ω) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (h₀ ω)]
  simp only [hnorm, ENNReal.toReal_natCast, one_div, ENNReal.rpow_natCast]

/-- A bound by an independent multiplier (A(3+C X)^2 Y) on the upper
exceptional event retains only the fourth moment of the lower score.
The Gaussian failure rate enters with exponent one eighth. -/
theorem localBlock_upperContribution {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (m : ℤ) (E : Set (ShellSequence d)) (X Y : ShellSequence d → ℝ)
    (F : ShellSequence d → ℝ≥0∞) (A C K c : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 ≤ K) (hX₀ : ∀ ω, 0 ≤ X ω) (hY₀ : ∀ ω, 0 ≤ Y ω)
    (hE : @MeasurableSet _ (Shell.upperSigma m) E)
    (hX : @Measurable _ ℝ (Shell.upperSigma m) _ X)
    (hY : @Measurable _ ℝ (Shell.lowerSigma m (Set.univ : Set (Vec d))) _ Y)
    (hXnorm : eLpNorm X 16 P.toMeasure ≤ ENNReal.ofReal K)
    (htail : P.toMeasure.real E ≤ Real.exp 1 * Real.exp (-c / γ))
    (hF : ∀ᵐ ω ∂P.toMeasure, ω ∈ E → F ω ≤ ENNReal.ofReal (A * (3 + C * X ω) ^ 2 * Y ω)) :
    (∫⁻ ω, (E.indicator F ω) ^ (4 : ℕ) ∂P.toMeasure) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (A * (3 + C * K) ^ 2 * Real.exp (1 / 8) * Real.exp (-c / (8 * γ))) *
        eLpNorm Y 4 P.toMeasure := by
  let M : ShellSequence d → ℝ := fun ω => 3 + C * X ω
  let Mₑ : ShellSequence d → ℝ≥0∞ := ENNReal.ofReal ∘ M
  let Yₑ : ShellSequence d → ℝ≥0∞ := ENNReal.ofReal ∘ Y
  have hM₀ (ω : ShellSequence d) : 0 ≤ M ω := by
    dsimp only [M]
    linarith only [mul_nonneg hC (hX₀ ω)]
  have hMm : @Measurable _ ℝ (Shell.upperSigma m) _ M :=
    measurable_const.add (measurable_const.mul hX)
  have hMm' := hMm.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hYm' := hY.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hMₑ : @Measurable _ _ (Shell.upperSigma m) _ Mₑ := hMm.ennreal_ofReal
  have hYₑ : @Measurable _ _ (Shell.lowerSigma m (Set.univ : Set (Vec d))) _ Yₑ :=
    hY.ennreal_ofReal
  have hMnorm : eLpNorm M 16 P.toMeasure ≤ ENNReal.ofReal (3 + C * K) := by
    change eLpNorm ((fun _ => (3 : ℝ)) + C • X) 16 P.toMeasure ≤ _
    have h := eLpNorm_add_le (μ := P.toMeasure)
      (p := (16 : ℝ≥0∞)) (f := fun _ => (3 : ℝ)) (g := C • X)
        (by norm_num)
    refine h.trans ?_
    rw [eLpNorm_const _ (by norm_num : (16 : ℝ≥0∞) ≠ 0) (NeZero.ne _), eLpNorm_const_smul]
    simp only [measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_of_nonneg hC,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg hC hK), ENNReal.ofReal_mul hC]
    exact add_le_add le_rfl (mul_le_mul_right hXnorm _)
  have hYnorm : (∫⁻ ω, Yₑ ω ^ (4 : ℕ) ∂P.toMeasure) ^ (1 / 4 : ℝ) =
      eLpNorm Y 4 P.toMeasure := by
    simpa only [Yₑ, Function.comp_apply, one_div, Nat.cast_ofNat] using
      localBlock_ofReal_pow_lintegral Y hYm'.aestronglyMeasurable hY₀ 4 (by norm_num)
  have hMpow : (∫⁻ ω, Mₑ ω ^ (16 : ℕ) ∂P.toMeasure) ^ (1 / 8 : ℝ) ≤
      ENNReal.ofReal ((3 + C * K) ^ 2) := by
    have hh := localBlock_ofReal_pow_lintegral (μ := P.toMeasure) M hMm'.aestronglyMeasurable hM₀ 16 (by norm_num)
    have h₁ := ENNReal.rpow_le_rpow (hh.trans_le hMnorm) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, ENNReal.rpow_ofNat,
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ 3 + C * K)] at h₁
    convert h₁ using 2 <;> norm_num [Mₑ, Function.comp_apply]
  have htail' : P.toMeasure E ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-c / γ)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P.toMeasure E)]
    exact ENNReal.ofReal_le_ofReal htail
  have hEt : (P.toMeasure E) ^ (1 / 8 : ℝ) ≤
      ENNReal.ofReal (Real.exp (1 / 8) * Real.exp (-c / (8 * γ))) := by
    refine (ENNReal.rpow_le_rpow htail' (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 8),
      Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul, one_mul]
    congr 2
    field_simp
  have hbound : ∀ᵐ ω ∂P.toMeasure,
      E.indicator F ω ≤ ENNReal.ofReal A *
        E.indicator (fun x => Mₑ x ^ (2 : ℕ) * Yₑ x) ω := by
    filter_upwards [hF] with ω hw
    by_cases hmem : ω ∈ E
    · simp only [Set.indicator_of_mem hmem, Mₑ, Yₑ, Function.comp_apply,
        ← ENNReal.ofReal_pow (hM₀ ω), ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hA]
      exact (hw hmem).trans_eq (congrArg ENNReal.ofReal (mul_assoc _ _ _))
    · simp [Set.indicator_of_notMem hmem]
  have hlin := lintegral_mono_ae (hbound.mono fun ω hw => pow_le_pow_left' hw 4)
  simp only [mul_pow] at hlin
  have hprodMeas : Measurable (fun x => Mₑ x ^ (2 : ℕ) * Yₑ x) := ((hMₑ.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl).pow_const (2 : ℕ)).mul
    (hYₑ.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl)
  have heMeas := Shell.restrictionSigma_le_ambient _ _ E hE
  have hind := ((hprodMeas.indicator heMeas).pow_const (4 : ℕ))
  rw [lintegral_const_mul _ hind] at hlin
  have ht := ENNReal.rpow_le_rpow hlin (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4),
    ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul] at ht
  norm_num only [Nat.cast_ofNat, mul_one_div, div_self (by norm_num : (4 : ℝ) ≠ 0),
    ENNReal.rpow_one] at ht
  refine ht.trans (mul_le_mul_right (localBlock_highEvent_fourth hP m Mₑ Yₑ E hMₑ hYₑ hE) _) |>.trans ?_
  rw [hYnorm]
  refine (mul_le_mul_right (mul_le_mul' (mul_le_mul' hMpow hEt) le_rfl) _).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hA,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ A * (3 + C * K) ^ 2)]
  congr 2
  ring

end SpontaneousStochasticity.LocalBlock
