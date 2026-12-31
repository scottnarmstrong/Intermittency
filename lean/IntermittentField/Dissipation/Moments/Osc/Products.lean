module

public import IntermittentField.Dissipation.Moments.Osc.Averages
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Products under the joint cell and shell average -/

public section

open MeasureTheory AnomalousScaling
open scoped ENNReal

namespace IntermittentField

/-- A bound uniform in the cell passes to the cell average. -/
theorem osc_lintegral_cellAvg_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (I : Set (Fin d → ℤ)) [Fintype I] [Nonempty I] {f : I → Ω → ℝ}
    (hf : ∀ y, Measurable (f y)) (hf₀ : ∀ y ω, 0 ≤ f y ω) {b : ℝ≥0∞}
    (h : ∀ y, (∫⁻ ω, ENNReal.ofReal (f y ω) ∂μ) ≤ b) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω) ∂μ) ≤ b := by
  rw [osc_lintegral_cellAvg μ I f hf hf₀]
  have hc : 0 < (Nat.card I : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := I))
  calc
    _ ≤ ENNReal.ofReal ((Nat.card I : ℝ)⁻¹) * ∑ _y : I, b :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ ↦ h y)
    _ = b := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        ← ENNReal.ofReal_natCast, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
        inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- Young's inequality bounds a product moment by the two moments at twice the order. -/
theorem osc_product_moment_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (I : Set (Fin d → ℤ)) [Fintype I] {A B : I → Ω → ℝ} {D p a b : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ y, Measurable (A y)) (hB : ∀ y, Measurable (B y))
    (hA₀ : ∀ y ω, 0 ≤ A y ω) (hB₀ : ∀ y ω, 0 ≤ B y ω)
    (hA₂ : (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ A y ω ^ (2 * p)) ∂μ) ≤ ENNReal.ofReal a)
    (hB₂ : (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ B y ω ^ (2 * p)) ∂μ) ≤ ENNReal.ofReal b) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ (D * (A y ω * B y ω)) ^ p) ∂μ) ≤
      ENNReal.ofReal (D ^ p * (a + b)) := by
  let V (F : I → Ω → ℝ) (ω : Ω) : ℝ := cellAvg I fun y ↦ (F y ω) ^ (2 * p)
  have hV₀ {F : I → Ω → ℝ} (hF : ∀ y ω, 0 ≤ F y ω) (ω : Ω) : 0 ≤ V F ω := by
    simp only [V, cellAvg, finsum_eq_sum_of_fintype]
    exact div_nonneg (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hF y ω) _) (Nat.cast_nonneg _)
  have hV {F : I → Ω → ℝ} (hF : ∀ y, Measurable (F y)) :
      Measurable (fun ω ↦ ENNReal.ofReal (V F ω)) := by
    simp only [V, cellAvg, finsum_eq_sum_of_fintype]
    exact ((Finset.measurable_sum _ fun y _ ↦
      (Real.continuous_rpow_const (by positivity)).measurable.comp (hF y)).div_const _).ennreal_ofReal
  have hy (y : I) (ω : Ω) :
      (D * (A y ω * B y ω)) ^ p ≤ D ^ p * (A y ω ^ (2 * p) + B y ω ^ (2 * p)) := by
    rw [Real.mul_rpow hD (mul_nonneg (hA₀ y ω) (hB₀ y ω)), Real.mul_rpow (hA₀ y ω) (hB₀ y ω)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hD _)
    rw [mul_comm 2 p, Real.rpow_mul (hA₀ y ω), Real.rpow_mul (hB₀ y ω), Real.rpow_two, Real.rpow_two]
    nlinarith only [sq_nonneg (A y ω ^ p - B y ω ^ p), mul_nonneg
      (Real.rpow_nonneg (hA₀ y ω) p) (Real.rpow_nonneg (hB₀ y ω) p)]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (D ^ p * (V A ω + V B ω)) ∂μ := by
      refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
      simp only [V, cellAvg, finsum_eq_sum_of_fintype, ← add_div, ← Finset.sum_add_distrib,
        ← mul_div_assoc, Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ hy y ω) (Nat.cast_nonneg _)
    _ = ENNReal.ofReal (D ^ p) *
        ((∫⁻ ω, ENNReal.ofReal (V A ω) ∂μ) + (∫⁻ ω, ENNReal.ofReal (V B ω) ∂μ)) := by
      simp only [ENNReal.ofReal_mul (Real.rpow_nonneg hD _),
        ENNReal.ofReal_add (hV₀ hA₀ _) (hV₀ hB₀ _)]
      have hm : Measurable (fun ω ↦ ENNReal.ofReal (V A ω) + ENNReal.ofReal (V B ω)) :=
        (hV hA).add (hV hB)
      rw [lintegral_const_mul _ hm, lintegral_add_left (hV hA)]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hD _)]
      rw [ENNReal.ofReal_add ha hb]
      exact mul_le_mul' le_rfl (add_le_add hA₂ hB₂)

end IntermittentField
