module

public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
import AnomalousScaling.SecondOrder.Slopes.Conditional
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

/-!
# Hölder estimates for the second-order chain

The conditional estimate of Step 2 and the weighted slope estimate of Step 3
in AZ `sections/11-second-order.tex:221-247`.
-/

public section

open MeasureTheory
open AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {Ω : Type*} {G mΩ : MeasurableSpace Ω}
  {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]

/-- Pull a slope's conditional power-mean bound through the integral against a lower-shell weight. -/
theorem so_lintegral_slope_power_le (hG : G ≤ mΩ)
    {A S Z : Ω → ℝ≥0∞} (hA : Measurable[G] A) (hS : AEMeasurable S μ) (hZ : Measurable[G] Z)
    {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) {K : ℝ≥0∞}
    (h : @foCondNorm Ω mΩ G μ u S ≤ᵐ[μ] fun ω ↦ K * Z ω) :
    (∫⁻ ω, A ω * S ω ^ t ∂μ) ≤ K ^ t * ∫⁻ ω, A ω * Z ω ^ t ∂μ := by
  rw [← so_lintegral_mul_condLExp (μ := μ) (X := fun ω ↦ S ω ^ t) hG hA (hS.pow_const t)]
  refine (lintegral_mono_ae (g := fun ω ↦ A ω * (K ^ t * Z ω ^ t)) ?_).trans ?_
  · filter_upwards [(so_condNorm_mono_exponent (μ := μ) hG ht htu hS).trans h] with ω hω
    have H := ENNReal.rpow_le_rpow hω ht.le
    rw [foCondNorm, ← ENNReal.rpow_mul, one_div_mul_cancel ht.ne',
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ ht.le] at H
    exact mul_le_mul' (le_refl (A ω)) H
  · apply le_of_eq
    calc
      (∫⁻ ω, A ω * (K ^ t * Z ω ^ t) ∂μ) =
          ∫⁻ ω, K ^ t * (A ω * Z ω ^ t) ∂μ := lintegral_congr fun _ ↦ by ac_rfl
      _ = _ := lintegral_const_mul'' (μ := μ) (f := fun ω ↦ A ω * Z ω ^ t) _
        (((hA.mono hG le_rfl).mul ((hZ.mono hG le_rfl).pow_const t)).aemeasurable)

/-- The conditional Hölder step with orders 4, 2 and 4, followed by the tower property. -/
theorem so_lintegral_conditional_mixed_le (hG : G ≤ mΩ)
    {A W R S Z : Ω → ℝ≥0∞} (hA : Measurable[G] A)
    (hW : AEMeasurable W μ) (hR : AEMeasurable R μ) (hS : AEMeasurable S μ)
    {p q u : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (hup : 2 * u ≤ p) {K B : ℝ≥0∞}
    (hZ : Measurable[G] Z)
    (hB : @foCondNorm Ω mΩ G μ 4 W ≤ᵐ[μ] fun _ ↦ B)
    (hK : @foCondNorm Ω mΩ G μ (4 * q) S ≤ᵐ[μ] fun ω ↦ K * Z ω) :
    (∫⁻ ω, A ω ^ (p - u) * (W ω * R ω ^ u * S ω ^ q) ∂μ) ≤
      (B * K ^ q) *
        (∫⁻ ω, A ω ^ p * Z ω ^ (2 * q) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, A ω ^ (p - 2 * u) * R ω ^ (2 * u) ∂μ) ^ (1 / 2 : ℝ) := by
  have ha : AEMeasurable A μ := (show Measurable[mΩ] A from hA.mono hG le_rfl).aemeasurable
  have hz : AEMeasurable Z μ := (show Measurable[mΩ] Z from hZ.mono hG le_rfl).aemeasurable
  let c := μ⁻[fun ω ↦ R ω ^ (2 * u) | G]
  have hc : Measurable[mΩ] c := (measurable_condLExp G μ (fun ω ↦ R ω ^ (2 * u))).mono hG le_rfl
  have h₁ := AnomalousScaling.Weighted.wtCondLExp_holder (μ := μ) hG (hR.pow_const u)
    (hW.mul (hS.pow_const q)) Real.HolderConjugate.two_two
  have h₂ := AnomalousScaling.Weighted.wtCondLExp_holder (μ := μ) hG (hW.pow_const (2 : ℝ))
    (hS.pow_const (2 * q)) Real.HolderConjugate.two_two
  have h₃ : μ⁻[fun ω ↦ W ω * R ω ^ u * S ω ^ q | G] ≤ᵐ[μ]
      fun ω ↦ (B * K ^ q) * (Z ω ^ q * c ω ^ (1 / 2 : ℝ)) := by
    have e₁ : (fun ω ↦ R ω ^ u * (W ω * S ω ^ q)) =
        fun ω ↦ W ω * R ω ^ u * S ω ^ q := funext fun _ ↦ by ac_rfl
    have e₂ : (fun ω ↦ (W ω * S ω ^ q) ^ (2 : ℝ)) =
        fun ω ↦ W ω ^ (2 : ℝ) * S ω ^ (2 * q) := funext fun _ ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul, mul_comm q]
    have ep (X : Ω → ℝ≥0∞) (a : ℝ) :
        (fun ω ↦ (X ω ^ a) ^ (2 : ℝ)) = fun ω ↦ X ω ^ (2 * a) := funext fun _ ↦ by
      rw [← ENNReal.rpow_mul, mul_comm a]
    simp only [Pi.mul_apply, e₁, e₂, ep R] at h₁
    rw [ep W, ep S] at h₂
    rw [show (2 : ℝ) * 2 = 4 by norm_num, show (2 : ℝ) * (2 * q) = 4 * q by ring] at h₂
    filter_upwards [h₁, h₂, hB, hK] with ω h₁ h₂ h₄ h₅
    change μ⁻[fun x ↦ W x ^ (4 : ℝ) | G] ω ^ (1 / 4 : ℝ) ≤ B at h₄
    change μ⁻[fun x ↦ S x ^ (4 * q) | G] ω ^ (1 / (4 * q)) ≤ K * Z ω at h₅
    have hs := ENNReal.rpow_le_rpow h₅ hq.le
    rw [← ENNReal.rpow_mul, show 1 / (4 * q) * q = 1 / 4 by field_simp,
      ENNReal.mul_rpow_of_nonneg _ _ hq.le] at hs
    have h₆ := ENNReal.rpow_le_rpow h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h₆
    rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at h₆
    exact h₁.trans ((mul_le_mul' (le_refl (c ω ^ (1 / 2 : ℝ))) (h₆.trans (mul_le_mul' h₄ hs))).trans_eq (by ac_rfl))
  let D := fun ω ↦ A ω ^ (p / 2 - u) * c ω ^ (1 / 2 : ℝ)
  let E := fun ω ↦ A ω ^ (p / 2) * Z ω ^ q
  have hD : AEMeasurable D μ := (ha.pow_const _).mul (hc.aemeasurable.pow_const _)
  have hE : AEMeasurable E μ := (ha.pow_const _).mul (hz.pow_const _)
  have hD₂ : (fun ω ↦ D ω ^ (2 : ℝ)) = fun ω ↦ A ω ^ (p - 2 * u) * c ω := by
    funext ω
    dsimp only [D]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (p / 2 - u) * 2 = p - 2 * u by ring,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hE₂ : (fun ω ↦ E ω ^ (2 : ℝ)) = fun ω ↦ A ω ^ p * Z ω ^ (2 * q) := by
    funext ω
    dsimp only [E]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, div_mul_cancel₀ _ two_ne_zero, mul_comm q]
  rw [← so_lintegral_mul_condLExp (μ := μ) (Q := fun ω ↦ A ω ^ (p - u))
    (X := fun ω ↦ W ω * R ω ^ u * S ω ^ q) hG (hA.pow_const (p - u))
    ((hW.mul (hR.pow_const u)).mul (hS.pow_const q))]
  calc
    _ ≤ ∫⁻ ω, (B * K ^ q) * (E ω * D ω) ∂μ := by
      refine lintegral_mono_ae (h₃.mono fun ω hω ↦ (mul_le_mul' (le_refl (A ω ^ (p - u))) hω).trans_eq ?_)
      dsimp only [D, E]
      rw [show p - u = p / 2 + (p / 2 - u) by ring,
        ENNReal.rpow_add_of_nonneg _ _ (by linarith : 0 ≤ p / 2) (by linarith : 0 ≤ p / 2 - u)]
      ac_rfl
    _ ≤ _ := by
      rw [lintegral_const_mul'' (μ := μ) (f := fun ω ↦ E ω * D ω) _ (hE.mul hD)]
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hE hD
      simp only [Pi.mul_apply, hD₂, hE₂] at h
      rw [← so_lintegral_mul_condLExp (μ := μ) (Q := fun ω ↦ A ω ^ (p - 2 * u))
        (X := fun ω ↦ R ω ^ (2 * u)) hG (hA.pow_const (p - 2 * u)) (hR.pow_const _),
        mul_assoc (B * K ^ q)]
      exact mul_le_mul' (le_refl (B * K ^ q)) h

end AnomalousScaling.SecondOrder
