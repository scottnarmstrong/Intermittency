module

public import AnomalousScaling.SecondOrder.Chain23.Cells
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import AnomalousScaling.SecondOrder.Chain23.High
import AnomalousScaling.SecondOrder.Chain23.Bounds
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Small and large exponents of the previous remainder

The probabilistic estimates used for (e.so.term), AZ
`sections/11-second-order.tex:217-247`, on a finite uniform family of cells.
-/

public section

open MeasureTheory
open AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {Ω ι : Type*} {G mΩ : MeasurableSpace Ω}
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
  {μ : @Measure Ω mΩ}

omit [Fintype ι] in
private theorem so_lintegral_cell_holder {ν : Measure ι} {L H : ι → ℝ≥0∞}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) [Countable ι] :
    (∫⁻ i, L i ^ a * H i ^ b ∂ν) ≤ (∫⁻ i, L i ∂ν) ^ a * (∫⁻ i, H i ∂ν) ^ b := by
  have hc : a⁻¹.HolderConjugate b⁻¹ :=
    ⟨by simpa only [inv_inv, inv_one] using hab, inv_pos.2 ha, inv_pos.2 hb⟩
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hc
    (measurable_of_countable (fun i ↦ L i ^ a)).aemeasurable
    (measurable_of_countable (fun i ↦ H i ^ b)).aemeasurable
  simpa only [Pi.mul_apply, one_div, inv_inv, ENNReal.rpow_rpow_inv ha.ne',
    ENNReal.rpow_rpow_inv hb.ne'] using hh

/-- Step 2 after inserting the weighted majorant and previous mixed moment. -/
theorem so_cell_small_power_bound [IsProbabilityMeasure μ] (hG : G ≤ mΩ)
    {A W R S Z : Ω × ι → ℝ≥0∞}
    (hA : ∀ i, Measurable[G] fun ω ↦ A (ω, i))
    (hW : ∀ i, AEMeasurable (fun ω ↦ W (ω, i)) μ)
    (hR : ∀ i, AEMeasurable (fun ω ↦ R (ω, i)) μ)
    (hS : ∀ i, AEMeasurable (fun ω ↦ S (ω, i)) μ)
    {p q u : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (hup : 2 * u ≤ p) {C K D P : ℝ≥0∞}
    (hZ : ∀ i, Measurable[G] fun ω ↦ Z (ω, i))
    (hC : ∀ i, @foCondNorm Ω mΩ G μ 4 (fun ω ↦ W (ω, i)) ≤ᵐ[μ] fun _ ↦ C)
    (hK : ∀ i, @foCondNorm Ω mΩ G μ (4 * q) (fun ω ↦ S (ω, i)) ≤ᵐ[μ] fun ω ↦ K * Z (ω, i)) :
    let ν : Measure ι := (Nat.card ι : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ i, (∫⁻ ω, A (ω, i) ^ p * Z (ω, i) ^ (2 * q) ∂μ) ∂ν) ≤ C ^ (2 * q) * P →
    (∫⁻ i, (∫⁻ ω, A (ω, i) ^ (p - 2 * u) * R (ω, i) ^ (2 * u) ∂μ) ∂ν) ≤ D ^ (2 * u) * P →
    (∫⁻ i, (∫⁻ ω, A (ω, i) ^ (p - u) * (W (ω, i) * R (ω, i) ^ u * S (ω, i) ^ q) ∂μ) ∂ν) ≤
      C * (C * K) ^ q * D ^ u * P := by
  intro ν h₁ h₂
  exact (so_cell_lintegral_conditional_mixed_le hG hA hW hR hS hq hu hup hZ hC hK).trans
    (so_chain_low_constants hq.le h₁ h₂)

/-- Step 3 after inserting the high-order remainder and weighted slope moments. -/
theorem so_cell_large_power_bound
    {A W R S : Ω × ι → ℝ≥0∞}
    (hA : ∀ i, AEMeasurable (fun ω ↦ A (ω, i)) μ)
    (hW : ∀ i, AEMeasurable (fun ω ↦ W (ω, i)) μ)
    (hR : ∀ i, AEMeasurable (fun ω ↦ R (ω, i)) μ)
    (hS : ∀ i, AEMeasurable (fun ω ↦ S (ω, i)) μ)
    {p q u C γ : ℝ} (hC : 1 ≤ C) (hγ : 0 < γ) (hq : 0 < q)
    (hu : p / 2 < u) (hup : u ≤ p - q) (hp : 0 < p) {P : ℝ≥0∞} :
    let ν : Measure ι := (Nat.card ι : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ i, (∫⁻ ω, W (ω, i) ^ (p / u) * R (ω, i) ^ p ∂μ) ∂ν) ≤
      ENNReal.ofReal C * ENNReal.ofReal (C * Real.sqrt (p * γ)) ^ p * P →
    (∫⁻ i, (∫⁻ ω, A (ω, i) ^ p * S (ω, i) ^ (q * p / (p - u)) ∂μ) ∂ν) ≤
      ENNReal.ofReal (C ^ (2 : ℕ) * Real.sqrt (p * γ)) ^ (q * p / (p - u)) * P →
    (∫⁻ i, (∫⁻ ω, W (ω, i) * R (ω, i) ^ u * (A (ω, i) ^ (p - u) * S (ω, i) ^ q) ∂μ) ∂ν) ≤
      ENNReal.ofReal C * ENNReal.ofReal (C ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q *
        ENNReal.ofReal (2 * C * Real.sqrt (p * γ)) ^ u * P := by
  intro ν h₁ h₂
  have hu₀ : 0 < u := by linarith only [hp, hu]
  have hpu : 0 < p - u := by linarith only [hq, hup]
  have hab : u / p + (p - u) / p = 1 := by
    rw [← add_div, show u + (p - u) = p by ring, div_self hp.ne']
  refine (lintegral_mono (fun i ↦ so_lintegral_high_power_le (hA i) (hW i) (hR i) (hS i) hq hu₀ hup)).trans ?_
  refine (so_lintegral_cell_holder (div_pos hu₀ hp) (div_pos hpu hp) hab).trans ?_
  exact so_chain_high_constants hC hγ hq hu hup hp h₁ h₂

end AnomalousScaling.SecondOrder
