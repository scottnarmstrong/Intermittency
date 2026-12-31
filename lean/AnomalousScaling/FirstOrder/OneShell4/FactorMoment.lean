module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Moment of the upper-shell factor

The three factors of `𝖷` in AZ 13:406 contribute two powers of the block
length. This estimate uses ordinary moments and allows dependence
between the factors.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Hölder's inequality for the factor `𝖷` in AZ 13:406. Here `Z`, `ξ`
and `T` are the nonnegative sizes before adding one. -/
theorem oneShell_band_factor_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z ξ T : Ω → ℝ} (hZ : AEStronglyMeasurable Z μ) (hξ : AEStronglyMeasurable ξ μ)
    (hT : AEStronglyMeasurable T μ)
    (hZ₀ : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hξ₀ : ∀ᵐ ω ∂μ, 0 ≤ ξ ω) {A B D γ : ℝ}
    (hZb : eLpNorm (fun ω ↦ 1 + Z ω) 48 μ ≤ ENNReal.ofReal A)
    (hξb : eLpNorm (fun ω ↦ 1 + ξ ω) 96 μ ≤ ENNReal.ofReal B)
    (hTb : eLpNorm (fun ω ↦ 1 + (√γ)⁻¹ * T ω) 32 μ ≤ ENNReal.ofReal D) :
    eLpNorm (fun ω ↦ (1 + Z ω) ^ 3 * (1 + ξ ω) ^ 3 * (1 + (√γ)⁻¹ * T ω)) 8 μ ≤
      ENNReal.ofReal A ^ 3 * ENNReal.ofReal B ^ 3 * ENNReal.ofReal D := by
  let U (ω : Ω) := 1 + Z ω
  let V (ω : Ω) := 1 + ξ ω
  let W (ω : Ω) := 1 + (√γ)⁻¹ * T ω
  have hU : AEStronglyMeasurable U μ := aestronglyMeasurable_const.add hZ
  have hV : AEStronglyMeasurable V μ := aestronglyMeasurable_const.add hξ
  have hW : AEStronglyMeasurable W μ := aestronglyMeasurable_const.add (hT.const_mul _)
  have hcub (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ) (hf₀ : ∀ᵐ ω ∂μ, 0 ≤ f ω)
      (p : ℝ≥0∞) : eLpNorm (fun ω ↦ f ω ^ 3) p μ = eLpNorm f (p * 3) μ ^ 3 := by
    have H := eLpNorm_norm_rpow (p := p) f hf (show (0 : ℝ) < 3 by norm_num)
    rw [← ENNReal.rpow_natCast]
    have he : (fun ω ↦ f ω ^ 3) =ᵐ[μ] fun ω ↦ ‖f ω‖ ^ (3 : ℝ) := hf₀.mono fun ω hω ↦ by
      change f ω ^ 3 = ‖f ω‖ ^ (3 : ℝ)
      rw [Real.norm_of_nonneg hω, Real.rpow_ofNat]
    rw [eLpNorm_congr_ae he]
    simpa only [ENNReal.ofReal_ofNat, Nat.cast_ofNat] using H
  have hU3 : eLpNorm (fun ω ↦ U ω ^ 3) 16 μ ≤ ENNReal.ofReal A ^ 3 := by
    rw [hcub U hU (hZ₀.mono fun _ h ↦ add_nonneg zero_le_one h), show (16 : ℝ≥0∞) * 3 = 48 by norm_num]
    exact pow_le_pow_left' hZb _
  have hV3 : eLpNorm (fun ω ↦ V ω ^ 3) 32 μ ≤ ENNReal.ofReal B ^ 3 := by
    rw [hcub V hV (hξ₀.mono fun _ h ↦ add_nonneg zero_le_one h), show (32 : ℝ≥0∞) * 3 = 96 by norm_num]
    exact pow_le_pow_left' hξb _
  have hholder (t : ℝ) (ht : 0 < t) :
      ENNReal.HolderTriple (ENNReal.ofReal (2 * t)) (ENNReal.ofReal (2 * t)) (ENNReal.ofReal t) := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos ht,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have : ENNReal.HolderTriple 32 32 16 := by
    convert hholder 16 (by norm_num) using 1 <;> norm_num
  have : ENNReal.HolderTriple 16 16 8 := by
    convert hholder 8 (by norm_num) using 1 <;> norm_num
  have hh : eLpNorm (fun ω ↦ V ω ^ 3 * W ω) 16 μ ≤
      eLpNorm (fun ω ↦ V ω ^ 3) 32 μ * eLpNorm W 32 μ :=
    eLpNorm_smul_le_mul_eLpNorm (hV.pow 3) hW
  have hk : eLpNorm (fun ω ↦ U ω ^ 3 * (V ω ^ 3 * W ω)) 8 μ ≤
      eLpNorm (fun ω ↦ U ω ^ 3) 16 μ * eLpNorm (fun ω ↦ V ω ^ 3 * W ω) 16 μ :=
    eLpNorm_smul_le_mul_eLpNorm (hU.pow 3) ((hV.pow 3).mul hW)
  simp_rw [mul_assoc]
  exact hk.trans (mul_le_mul' hU3 (hh.trans (mul_le_mul' hV3 hTb)))

end AnomalousScaling.FirstOrder
