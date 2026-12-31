module

public import Mathlib.MeasureTheory.Measure.Count
public import AnomalousScaling.SecondOrder.Chain23.Holder
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Averaging the low powers of the chain remainder

Conditional Hölder estimates are made at a fixed cell. Cauchy–Schwarz on the
normalized cell measure then gives the product of the two averaged moments,
as in AZ `sections/11-second-order.tex:225-229`.
-/

public section

open MeasureTheory
open AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {Ω ι : Type*} {G mΩ : MeasurableSpace Ω}
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
  {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]

/-- The cell-average version of the low-power conditional Hölder estimate. -/
theorem so_cell_lintegral_conditional_mixed_le (hG : G ≤ mΩ)
    {A W R S Z : Ω × ι → ℝ≥0∞}
    (hA : ∀ i, Measurable[G] fun ω ↦ A (ω, i))
    (hW : ∀ i, AEMeasurable (fun ω ↦ W (ω, i)) μ)
    (hR : ∀ i, AEMeasurable (fun ω ↦ R (ω, i)) μ)
    (hS : ∀ i, AEMeasurable (fun ω ↦ S (ω, i)) μ)
    {p q u : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (hup : 2 * u ≤ p) {K B : ℝ≥0∞}
    (hZ : ∀ i, Measurable[G] fun ω ↦ Z (ω, i))
    (hB : ∀ i, @foCondNorm Ω mΩ G μ 4 (fun ω ↦ W (ω, i)) ≤ᵐ[μ] fun _ ↦ B)
    (hK : ∀ i, @foCondNorm Ω mΩ G μ (4 * q) (fun ω ↦ S (ω, i)) ≤ᵐ[μ] fun ω ↦ K * Z (ω, i)) :
    let ν : Measure ι := (Nat.card ι : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ i, (∫⁻ ω, A (ω, i) ^ (p - u) * (W (ω, i) * R (ω, i) ^ u * S (ω, i) ^ q) ∂μ) ∂ν) ≤
      (B * K ^ q) *
        (∫⁻ i, (∫⁻ ω, A (ω, i) ^ p * Z (ω, i) ^ (2 * q) ∂μ) ∂ν) ^ (1 / 2 : ℝ) *
        (∫⁻ i, (∫⁻ ω, A (ω, i) ^ (p - 2 * u) * R (ω, i) ^ (2 * u) ∂μ) ∂ν) ^ (1 / 2 : ℝ) := by
  intro ν
  let L : ι → ℝ≥0∞ := fun i ↦ ∫⁻ ω, A (ω, i) ^ p * Z (ω, i) ^ (2 * q) ∂μ
  let H : ι → ℝ≥0∞ := fun i ↦ ∫⁻ ω, A (ω, i) ^ (p - 2 * u) * R (ω, i) ^ (2 * u) ∂μ
  calc
    _ ≤ ∫⁻ i, (B * K ^ q) * (L i ^ (1 / 2 : ℝ) * H i ^ (1 / 2 : ℝ)) ∂ν := by
      exact lintegral_mono fun i ↦ (so_lintegral_conditional_mixed_le hG (hA i) (hW i)
        (hR i) (hS i) hq hu hup (hZ i) (hB i) (hK i)).trans_eq (mul_assoc _ _ _)
    _ ≤ _ := by
      rw [lintegral_const_mul _ (measurable_of_countable _), mul_assoc (B * K ^ q)]
      have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
        (measurable_of_countable (fun i ↦ L i ^ (1 / 2 : ℝ))).aemeasurable
        (measurable_of_countable (fun i ↦ H i ^ (1 / 2 : ℝ))).aemeasurable
      have hp (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      simp only [Pi.mul_apply, hp] at hc
      exact mul_le_mul' (le_refl (B * K ^ q)) hc

end AnomalousScaling.SecondOrder
