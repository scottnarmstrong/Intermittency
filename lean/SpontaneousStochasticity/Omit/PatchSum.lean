module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # The finite patch sum and its outer-cube normalization -/

public section

namespace SpontaneousStochasticity.Omit

open MeasureTheory
open scoped ENNReal

/-- The factor from the number of patches and the energy from bounded
overlap both cancel the cube-volume ratio in the normalized pairing. -/
theorem omission_patch_sum_expectation {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Finset ι) {f : Ω → ℝ} (fᵢ : ι → Ω → ℝ) (N B C : ℝ)
    (hN : 0 < N) (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf : ∀ᵐ ω ∂μ, f ω = N⁻¹ * ∑ i ∈ T, fᵢ i ω)
    (hi : ∀ i ∈ T, Integrable (fᵢ i) μ)
    (E : ι → ℝ≥0∞) {ρ : ℝ≥0∞}
    (hLoc : ∀ i ∈ T, ENNReal.ofReal |∫ ω, fᵢ i ω ∂μ| ≤ ρ * E i)
    (hE : ∑ i ∈ T, E i ≤ ENNReal.ofReal (N * C * B)) :
    Integrable f μ ∧ ENNReal.ofReal |∫ ω, f ω ∂μ| ≤ ENNReal.ofReal (C * B) * ρ := by
  have hsum : Integrable (fun ω => ∑ i ∈ T, fᵢ i ω) μ := integrable_finsetSum _ hi
  refine ⟨(hsum.const_mul N⁻¹).congr (show f =ᵐ[μ] _ from hf).symm, ?_⟩
  rw [integral_congr_ae hf, integral_const_mul, integral_finsetSum _ hi, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le),
    ENNReal.ofReal_mul (inv_nonneg.mpr hN.le)]
  have he : ENNReal.ofReal |∑ i ∈ T, ∫ ω, fᵢ i ω ∂μ| ≤ ρ * ∑ i ∈ T, E i := by
    refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _), Finset.mul_sum]
    exact Finset.sum_le_sum hLoc
  refine (mul_le_mul' le_rfl (he.trans (mul_le_mul' le_rfl hE))).trans_eq ?_
  rw [ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_mul (mul_nonneg hN.le hC),
    ENNReal.ofReal_mul hN.le, ENNReal.ofReal_mul hC]
  have hNe : ENNReal.ofReal N ≠ 0 := (ENNReal.ofReal_pos.mpr hN).ne'
  calc
    _ = ((ENNReal.ofReal N)⁻¹ * ENNReal.ofReal N) *
        (ENNReal.ofReal C * ENNReal.ofReal B) * ρ := by ac_rfl
    _ = _ := by
      rw [ENNReal.inv_mul_cancel hNe ENNReal.ofReal_ne_top, one_mul]

end SpontaneousStochasticity.Omit
