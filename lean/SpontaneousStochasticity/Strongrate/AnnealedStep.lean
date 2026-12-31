module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Summing the three annealed errors of the induction step -/

public section

namespace SpontaneousStochasticity.Strongrate

open MeasureTheory Filter
open scoped ENNReal BigOperators

/-- A pointwise bound by the three terms of the split implies the sum of
their annealed norms, with the finite tested-cell sum outside the norm. -/
theorem strongrate_eLpNorm_three_terms {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w u H : Ω → ℝ} {a b c : ℝ} (S : Finset ι) (G : ι → Ω → ℝ)
    (hw : AEStronglyMeasurable w P) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ᵐ j ∂P, ‖w j‖ ≤ a * u j + b * ∑ i ∈ S, G i j + c * H j) :
    eLpNorm w 2 P ≤ ENNReal.ofReal a * eLpNorm u 2 P +
      ENNReal.ofReal b * (∑ i ∈ S, eLpNorm (G i) 2 P) + ENNReal.ofReal c * eLpNorm H 2 P := by
  let V := ∑ i ∈ S, G i
  have hh : ∀ᵐ j ∂P, ‖w j‖ ≤ ((a • u + b • V) + c • H) j := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, V, Finset.sum_apply] using h
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hsum : eLpNorm V 2 P ≤ ∑ i ∈ S, eLpNorm (G i) 2 P :=
    eLpNorm_sum_le hp
  have h₁ : eLpNorm (a • u + b • V) 2 P ≤ eLpNorm (a • u) 2 P + eLpNorm (b • V) 2 P :=
    eLpNorm_add_le hp
  have h₂ : eLpNorm (a • u + b • V + c • H) 2 P ≤
      eLpNorm (a • u + b • V) 2 P + eLpNorm (c • H) 2 P := eLpNorm_add_le hp
  refine (eLpNorm_mono_ae_real hw hh).trans (h₂.trans ((add_le_add h₁ le_rfl).trans ?_))
  rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_const_smul,
    ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, Real.norm_of_nonneg hc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_right hsum _)) le_rfl

end SpontaneousStochasticity.Strongrate
