module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import AnomalousScaling.SecondOrder.Chain23.Product
import AnomalousScaling.SecondOrder.Chain23.Sum
import AnomalousScaling.SecondOrder.Chain1.Interpolation
import Mathlib.Tactic.Linarith

/-!
# Integrating the chain expansion

The proofs at AZ `sections/11-second-order.tex:183-185,249-253` apply
Hölder and the binomial estimate on the environment–cell product.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Countable ι] {μ : Measure Ω} {ν : Measure ι} [SFinite μ] [SFinite ν]

/-- Integrate the binomial expansion on the environment–cell product (for every `p ≥ 1`). -/
theorem so_cell_chain_binomial_of_one_le {X A R : Ω × ι → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (fun ω ↦ X (ω, i)) μ)
    (hA : ∀ i, AEMeasurable (fun ω ↦ A (ω, i)) μ)
    (hR : ∀ i, AEMeasurable (fun ω ↦ R (ω, i)) μ)
    {p q C C' γ : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hγ : 0 ≤ γ)
    (hsmall : C * Real.sqrt (2 * p * γ) ≤ 1) (hexp : 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1)
    (hlarge : 128 * C' * Real.sqrt (p * γ) ≤ 1) {P : ℝ≥0∞}
    (hterm : ∀ u ∈ Set.Icc (0 : ℝ) (p - q), (∫⁻ i, (∫⁻ ω,
      X (ω, i) * (A (ω, i) ^ (p - u) * R (ω, i) ^ u) ∂μ) ∂ν) ≤
      P * ENNReal.ofReal (if u ≤ p / 2 then (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u
        else (2 * C' * Real.sqrt (p * γ)) ^ u)) :
    (∫⁻ i, (∫⁻ ω, X (ω, i) * ((A (ω, i) + R (ω, i)) ^ (p - q) * A (ω, i) ^ q) ∂μ) ∂ν) ≤ 5 * P := by
  have hX' : AEMeasurable X (μ.prod ν) := so_aemeasurable_countable_cells hX
  have hA' : AEMeasurable A (μ.prod ν) := so_aemeasurable_countable_cells hA
  have hR' : AEMeasurable R (μ.prod ν) := so_aemeasurable_countable_cells hR
  rw [← lintegral_prod_symm (fun z ↦ X z * ((A z + R z) ^ (p - q) * A z ^ q))
    (hX'.mul (((hA'.add hR').pow_const _).mul (hA'.pow_const _)))]
  refine so_lintegral_chain_binomial_of_one_le hX' hA' hR' hp hq hqp hC hC' hγ hsmall hexp hlarge ?_
  intro u hu
  rw [lintegral_prod_symm (fun z ↦ X z * (A z ^ (p - u) * R z ^ u))
    (hX'.mul ((hA'.pow_const _).mul (hR'.pow_const _)))]
  exact hterm u hu

/-- Integrate the binomial expansion on the environment–cell product. -/
theorem so_cell_chain_binomial_le {X A R : Ω × ι → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (fun ω ↦ X (ω, i)) μ)
    (hA : ∀ i, AEMeasurable (fun ω ↦ A (ω, i)) μ)
    (hR : ∀ i, AEMeasurable (fun ω ↦ R (ω, i)) μ)
    {p q C C' γ : ℝ} (hp : 2 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hγ : 0 ≤ γ)
    (hsmall : C * Real.sqrt (2 * p * γ) ≤ 1) (hexp : 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1)
    (hlarge : 128 * C' * Real.sqrt (p * γ) ≤ 1) {P : ℝ≥0∞}
    (hterm : ∀ u ∈ Set.Icc (0 : ℝ) (p - q), (∫⁻ i, (∫⁻ ω,
      X (ω, i) * (A (ω, i) ^ (p - u) * R (ω, i) ^ u) ∂μ) ∂ν) ≤
      P * ENNReal.ofReal (if u ≤ p / 2 then (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u
        else (2 * C' * Real.sqrt (p * γ)) ^ u)) :
    (∫⁻ i, (∫⁻ ω, X (ω, i) * ((A (ω, i) + R (ω, i)) ^ (p - q) * A (ω, i) ^ q) ∂μ) ∂ν) ≤ 5 * P :=
  so_cell_chain_binomial_of_one_le hX hA hR (one_le_two.trans hp) hq hqp hC hC' hγ hsmall hexp hlarge hterm

/-- The order-one bound interpolates down to every positive order below one. -/
theorem so_cell_chain_small_order_le {A R : Ω × ι → ℝ≥0∞}
    (hA : ∀ i, AEMeasurable (fun ω ↦ A (ω, i)) μ)
    (hR : ∀ i, AEMeasurable (fun ω ↦ R (ω, i)) μ)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hq₁ : q ≤ 1) {K P : ℝ≥0∞}
    (h₀ : (∫⁻ i, (∫⁻ ω, A (ω, i) ^ p ∂μ) ∂ν) ≤ P)
    (h₁ : (∫⁻ i, (∫⁻ ω, A (ω, i) ^ (p - 1) * R (ω, i) ∂μ) ∂ν) ≤ K * P) :
    (∫⁻ i, (∫⁻ ω, A (ω, i) ^ (p - q) * R (ω, i) ^ q ∂μ) ∂ν) ≤ K ^ q * P := by
  have hA' : AEMeasurable A (μ.prod ν) := so_aemeasurable_countable_cells hA
  have hR' : AEMeasurable R (μ.prod ν) := so_aemeasurable_countable_cells hR
  let L := fun z ↦ A z ^ p
  let H := fun z ↦ A z ^ (p - 1) * R z
  have hL : AEMeasurable L (μ.prod ν) := hA'.pow_const _
  have hH : AEMeasurable H (μ.prod ν) := (hA'.pow_const _).mul hR'
  have h := so_lintegral_mixed_le (X := fun _ ↦ 1) aemeasurable_const hL hH hq hq₁
  have he (z : Ω × ι) : L z ^ (1 - q) * H z ^ q = A z ^ (p - q) * R z ^ q := by
    dsimp only [L, H]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg (zero_le_one.trans hp) (sub_nonneg.2 hq₁))
        (mul_nonneg (sub_nonneg.2 hp) hq.le), show p * (1 - q) + (p - 1) * q = p - q by ring]
  simp only [one_mul, ENNReal.rpow_one, div_one, he] at h
  rw [lintegral_prod_symm L hL, lintegral_prod_symm H hH] at h
  rw [← lintegral_prod_symm (fun z ↦ A z ^ (p - q) * R z ^ q)
    ((hA'.pow_const _).mul (hR'.pow_const _))]
  refine h.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h₀ (sub_nonneg.2 hq₁))
    (ENNReal.rpow_le_rpow h₁ hq.le)).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← mul_assoc, mul_comm (P ^ (1 - q)), mul_assoc,
    ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hq₁) hq.le, sub_add_cancel, ENNReal.rpow_one]

end AnomalousScaling.SecondOrder
