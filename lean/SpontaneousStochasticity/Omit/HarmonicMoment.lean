module

public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The order-four harmonic energy majorant -/

public section

namespace SpontaneousStochasticity.Omit

open MeasureTheory
open scoped ENNReal

/-- The order-six oscillation and the squared order-24 ellipticity
majorant give the order-four harmonic energy bound. -/
theorem omission_harmonic_majorant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z E : Ω → ℝ} (hZ : MemLp Z 24 μ) (hE : MemLp E 6 μ)
    {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hZn : eLpNorm Z 24 μ ≤ ENNReal.ofReal A)
    (hEn : eLpNorm E 6 μ ≤ ENNReal.ofReal B) :
    let V := fun ω => C * Z ω ^ 2 * E ω
    MemLp V 4 μ ∧ eLpNorm V 4 μ ≤ ENNReal.ofReal (C * A ^ 2 * B) := by
  let : ENNReal.HolderTriple 24 24 12 := by
    have H : (24 : ℝ).HolderTriple 24 12 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using H.ennrealOfReal
  let : ENNReal.HolderTriple 12 6 4 := by
    have H : (12 : ℝ).HolderTriple 6 4 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using H.ennrealOfReal
  let Z₂ := Z * Z
  have hZ₂ : MemLp Z₂ 12 μ := hZ.smul hZ
  have hZ₂norm : eLpNorm Z₂ 12 μ ≤ ENNReal.ofReal (A ^ 2) := by
    rw [ENNReal.ofReal_pow hA, pow_two]
    exact (eLpNorm_smul_le_mul_eLpNorm hZ.aestronglyMeasurable hZ.aestronglyMeasurable).trans
      (mul_le_mul' hZn hZn)
  let W := Z₂ * E
  have hW : MemLp W 4 μ := hZ₂.smul hE
  have hWn : eLpNorm W 4 μ ≤ ENNReal.ofReal (A ^ 2 * B) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    exact (eLpNorm_smul_le_mul_eLpNorm hZ₂.aestronglyMeasurable hE.aestronglyMeasurable).trans
      (mul_le_mul' hZ₂norm hEn)
  intro V
  have hEq : V = C • W := by
    funext ω
    change C * Z ω ^ 2 * E ω = C * ((Z ω * Z ω) * E ω)
    ring
  rw [hEq, eLpNorm_const_smul, Real.enorm_eq_ofReal hC, mul_assoc, ENNReal.ofReal_mul hC]
  exact ⟨hW.const_smul C, mul_le_mul' le_rfl hWn⟩

end SpontaneousStochasticity.Omit
