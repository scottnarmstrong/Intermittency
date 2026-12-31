module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Hölder's inequality for the local-depth multiplier -/

public section

namespace SpontaneousStochasticity.Energy

open MeasureTheory
open scoped ENNReal

/-- The order-`128` moment of the depth multiplier is the order-`64`
moment of its square, as used in sections/06-rate.tex:88. -/
theorem block_depth_factor_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (d : ℕ) {N : Ω → ℕ∞} (hN : Measurable N) {B : ℝ} (hB : 0 ≤ B)
    (hint : (∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (64 * (d : ℝ) * ((N ω).toNat : ℝ))) ∂μ) ≤
      ENNReal.ofReal B) :
    let M := fun ω => (3 : ℝ) ^ ((d : ℝ) * ((N ω).toNat : ℝ) / 2)
    MemLp M 128 μ ∧ eLpNorm M 128 μ ≤ ENNReal.ofReal (B ^ (1 / 128 : ℝ)) := by
  intro M
  have hn : Measurable fun ω => (N ω).toNat :=
    (measurable_of_countable ENat.toNat).comp hN
  have hM : Measurable M :=
    (Real.continuous_const_rpow (by norm_num : (3 : ℝ) ≠ 0)).measurable.comp
      ((measurable_const.mul ((measurable_of_countable fun n : ℕ => (n : ℝ)).comp hn)).div_const _)
  have he (ω : Ω) : ‖M ω‖ₑ ^ (128 : ℝ) =
      ENNReal.ofReal ((3 : ℝ) ^ (64 * (d : ℝ) * ((N ω).toNat : ℝ))) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _) (by norm_num)]
    rw [← Real.rpow_mul (by norm_num)]
    congr 2
    ring
  have hbound : eLpNorm M 128 μ ≤ ENNReal.ofReal (B ^ (1 / 128 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hM.aestronglyMeasurable, show (128 : ℝ≥0∞).toReal = 128 by norm_num]
    simp_rw [he]
    rw [← ENNReal.ofReal_rpow_of_nonneg hB (by norm_num)]
    exact ENNReal.rpow_le_rpow hint (by norm_num)
  exact ⟨memLp_iff.mpr (hbound.trans_lt ENNReal.ofReal_lt_top), hbound⟩

/-- Two order-128 norms give the order-64 bound in the pointwise energy
comparison, including the deterministic factor from the ceiling. -/
theorem block_energy_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D M U : Ω → ℝ} (hD : AEStronglyMeasurable D μ)
    (hM : MemLp M 128 μ) (hU : MemLp U 128 μ) {K B C : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hMn : eLpNorm M 128 μ ≤ ENNReal.ofReal B) (hUn : eLpNorm U 128 μ ≤ ENNReal.ofReal C)
    (hpoint : ∀ᵐ ω ∂μ, ‖D ω‖ ≤ K * (M ω * U ω)) :
    MemLp D 64 μ ∧ eLpNorm D 64 μ ≤ ENNReal.ofReal (K * (B * C)) := by
  let : ENNReal.HolderTriple 128 128 64 := by
    have hh : (128 : ℝ).HolderTriple 128 64 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using hh.ennrealOfReal
  have hprod := eLpNorm_smul_le_mul_eLpNorm (p := 128) (q := 128) (r := 64)
    hM.aestronglyMeasurable hU.aestronglyMeasurable
  have hreal : (fun ω => K * (M ω * U ω)) = K • (M • U) := rfl
  have hbound : eLpNorm D 64 μ ≤ ENNReal.ofReal (K * (B * C)) := by
    refine (eLpNorm_mono_ae_real hD hpoint).trans ?_
    rw [hreal, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hK,
      ENNReal.ofReal_mul hK, ENNReal.ofReal_mul hB]
    exact mul_le_mul_right (hprod.trans (mul_le_mul' hMn hUn)) _
  exact ⟨memLp_iff.mpr (hbound.trans_lt ENNReal.ofReal_lt_top), hbound⟩

end SpontaneousStochasticity.Energy
