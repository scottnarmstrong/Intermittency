module

public import SpontaneousStochasticity.Energy.BadMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The common exceptional-event cost -/

public section

namespace SpontaneousStochasticity.Energy

open MeasureTheory
open scoped ENNReal

/-- Hölder on the three crude factors and the exceptional indicator gives
the error with the exact factor `P(bad) ^ (1 / 256)`. -/
theorem block_bad_upper_cost {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S)
    {R : Ω → E} (hR : AEStronglyMeasurable R μ) {X Y Z : Ω → ℝ}
    (hX : MemLp X 256 μ) (hY : MemLp Y 256 μ) (hZ : MemLp Z 256 μ)
    {C K W : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hW : 0 ≤ W)
    (hXn : eLpNorm X 256 μ ≤ ENNReal.ofReal K)
    (hYn : eLpNorm Y 256 μ ≤ ENNReal.ofReal K)
    (hZn : eLpNorm Z 256 μ ≤ ENNReal.ofReal K)
    (hpt : ∀ᵐ ω ∂μ, ω ∈ S → ‖R ω‖ ≤ (C * W) * (X ω * Y ω * Z ω)) :
    MemLp (S.indicator R) 64 μ ∧
      eLpNorm (S.indicator R) 64 μ ≤
        ENNReal.ofReal ((C * K ^ 3) * (W * (μ S).toReal ^ (1 / 256 : ℝ))) := by
  obtain ⟨hb, hbo⟩ := block_bad_moment_holder hS hR hX hY hZ (mul_nonneg hC hW) hpt
  refine ⟨hb, hbo.trans ?_⟩
  have hp : (μ S) ^ (1 / 256 : ℝ) = ENNReal.ofReal ((μ S).toReal ^ (1 / 256 : ℝ)) := by
    symm
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 256),
      ENNReal.ofReal_toReal (measure_ne_top μ S)]
  refine le_trans ?_ (show ENNReal.ofReal (C * W) * ((μ S) ^ (1 / 256 : ℝ) *
    (ENNReal.ofReal K * ENNReal.ofReal K * ENNReal.ofReal K)) ≤ _ from ?_)
  · gcongr
  · refine le_of_eq ?_
    rw [hp, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (mul_nonneg hK hK),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg hC hW)]
    congr 1
    ring

/-- The energy on the exceptional event uses order 128 for the top energy
and the indicator, as in sections/06-rate.tex:250–253. -/
theorem block_bad_lower_cost {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S)
    {D Z : Ω → ℝ} (hD : AEStronglyMeasurable D μ) (hZ : MemLp Z 128 μ)
    {U : ℝ} (hU : 0 ≤ U) (hpt : ∀ᵐ ω ∂μ, ω ∈ S → ‖D ω‖ ≤ U * Z ω) :
    eLpNorm (S.indicator D) 64 μ ≤
      ENNReal.ofReal U * ((μ S) ^ (1 / 128 : ℝ) * eLpNorm Z 128 μ) := by
  let I := S.indicator (fun _ : Ω => (1 : ℝ))
  have hi : eLpNorm I 128 μ = (μ S) ^ (1 / 128 : ℝ) := by
    rw [eLpNorm_indicator_const hS.nullMeasurableSet (by norm_num) (by norm_num),
      show (128 : ℝ≥0∞).toReal = 128 by norm_num, ← ofReal_norm, norm_one,
      ENNReal.ofReal_one, one_mul]
  have hI : MemLp I 128 μ :=
    memLp_iff.mpr (hi.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top μ S)))
  let : ENNReal.HolderTriple 128 128 64 := by
    have hh : (128 : ℝ).HolderTriple 128 64 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using hh.ennrealOfReal
  have he : ∀ᵐ ω ∂μ, ‖S.indicator D ω‖ ≤ (U • (I • Z)) ω := by
    filter_upwards [hpt] with ω hw
    change ‖S.indicator D ω‖ ≤ U * (I ω * Z ω)
    by_cases h : ω ∈ S
    · simpa only [I, Set.indicator_of_mem h, one_mul] using hw h
    · simp [I, h]
  refine (eLpNorm_mono_ae_real (hD.indicator hS) he).trans ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hU, ← hi]
  gcongr
  exact eLpNorm_smul_le_mul_eLpNorm hI.aestronglyMeasurable hZ.aestronglyMeasurable

/-- The same exceptional cost absorbs the lower error, by monotonicity of
powers of a probability and the smaller volume exponent. -/
theorem block_bad_lower_relax {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Set Ω) (d : ℕ) {h : ℤ} (hh : 0 ≤ h)
    {Z : Ω → ℝ} {K : ℝ} (hZn : eLpNorm Z 128 μ ≤ ENNReal.ofReal K) :
    ENNReal.ofReal ((3 : ℝ) ^ ((h : ℝ) * (d : ℝ) / 2)) *
      ((μ S) ^ (1 / 128 : ℝ) * eLpNorm Z 128 μ) ≤
    ENNReal.ofReal (K * ((3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * (h : ℝ)) *
      (μ S).toReal ^ (1 / 256 : ℝ))) := by
  have hpow : (μ S) ^ (1 / 128 : ℝ) ≤ (μ S) ^ (1 / 256 : ℝ) :=
    ENNReal.rpow_le_rpow_of_exponent_ge (prob_le_one : μ S ≤ 1) (by norm_num)
  have hscale : (3 : ℝ) ^ ((h : ℝ) * (d : ℝ) / 2) ≤
      (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * (h : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hhr : 0 ≤ (h : ℝ) := by exact_mod_cast hh
    nlinarith only [hhr]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hscale) (mul_le_mul' hpow hZn)).trans_eq ?_
  have hp : (μ S) ^ (1 / 256 : ℝ) = ENNReal.ofReal ((μ S).toReal ^ (1 / 256 : ℝ)) := by
    symm
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 256),
      ENNReal.ofReal_toReal (measure_ne_top μ S)]
  rw [hp, ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end SpontaneousStochasticity.Energy
