module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Hölder bounds for the moments restricted to the exceptional event -/

public section

namespace SpontaneousStochasticity.Energy

open MeasureTheory
open scoped ENNReal

private theorem energy_holder_256_128 : ENNReal.HolderTriple 256 256 128 := by
  have h : (256 : ℝ).HolderTriple 256 128 := by norm_num [Real.holderTriple_iff]
  simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal

private theorem energy_holder_128_64 : ENNReal.HolderTriple 128 128 64 := by
  have h : (128 : ℝ).HolderTriple 128 64 := by norm_num [Real.holderTriple_iff]
  simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal

/-- On the bad event the three crude-bound factors, each of order 256,
and the indicator give the order-64 bound of sections/06-rate.tex:233–235.
The lemma applies to any normed residual dominated by their product. -/
theorem block_bad_moment_holder {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Set Ω} (hS : MeasurableSet S)
    {R : Ω → E} (hR : AEStronglyMeasurable R μ) {X Y Z : Ω → ℝ}
    (hX : MemLp X 256 μ) (hY : MemLp Y 256 μ) (hZ : MemLp Z 256 μ)
    {K : ℝ} (hK : 0 ≤ K) (hpt : ∀ᵐ ω ∂μ, ω ∈ S → ‖R ω‖ ≤ K * (X ω * Y ω * Z ω)) :
    MemLp (S.indicator R) 64 μ ∧
      eLpNorm (S.indicator R) 64 μ ≤
        ENNReal.ofReal K * ((μ S) ^ (1 / 256 : ℝ) *
          (eLpNorm X 256 μ * eLpNorm Y 256 μ * eLpNorm Z 256 μ)) := by
  let I := S.indicator (fun _ : Ω => (1 : ℝ))
  have hi : eLpNorm I 256 μ = (μ S) ^ (1 / 256 : ℝ) := by
    rw [eLpNorm_indicator_const hS.nullMeasurableSet (by norm_num) (by norm_num),
      show (256 : ℝ≥0∞).toReal = 256 by norm_num, ← ofReal_norm, norm_one,
      ENNReal.ofReal_one, one_mul]
  have hI : MemLp I 256 μ := by
    refine memLp_iff.mpr (hi.trans_lt ?_)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top μ S)
  let : ENNReal.HolderTriple 256 256 128 := energy_holder_256_128
  let : ENNReal.HolderTriple 128 128 64 := energy_holder_128_64
  have hIX := eLpNorm_smul_le_mul_eLpNorm (p := 256) (q := 256) (r := 128)
    hI.aestronglyMeasurable hX.aestronglyMeasurable
  have hYZ := eLpNorm_smul_le_mul_eLpNorm (p := 256) (q := 256) (r := 128)
    hY.aestronglyMeasurable hZ.aestronglyMeasurable
  have hprod := eLpNorm_smul_le_mul_eLpNorm (p := 128) (q := 128) (r := 64)
    (hI.smul (r := 128) hX).aestronglyMeasurable
    (hY.smul (r := 128) hZ).aestronglyMeasurable
  let U := (I • X) • (Y • Z)
  have he : ∀ᵐ ω ∂μ, ‖S.indicator R ω‖ ≤ (K • U) ω := by
    filter_upwards [hpt] with ω hw
    change ‖S.indicator R ω‖ ≤ K * ((S.indicator (fun _ => (1 : ℝ)) ω * X ω) * (Y ω * Z ω))
    by_cases h : ω ∈ S
    · simp only [Set.indicator_of_mem h, one_mul]
      simpa only [mul_assoc] using hw h
    · simp only [Set.indicator_of_notMem h, norm_zero, zero_mul, mul_zero, le_refl]
  have hbound : eLpNorm (S.indicator R) 64 μ ≤
      ENNReal.ofReal K * ((μ S) ^ (1 / 256 : ℝ) *
        (eLpNorm X 256 μ * eLpNorm Y 256 μ * eLpNorm Z 256 μ)) := calc
    eLpNorm (S.indicator R) 64 μ ≤ eLpNorm (K • U) 64 μ :=
      eLpNorm_mono_ae_real (hR.indicator hS) he
    _ ≤ ENNReal.ofReal K * ((eLpNorm I 256 μ * eLpNorm X 256 μ) *
        (eLpNorm Y 256 μ * eLpNorm Z 256 μ)) := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hK]
      exact mul_le_mul_right (hprod.trans (mul_le_mul' hIX hYZ)) _
    _ = _ := by rw [hi]; simp only [mul_assoc]
  refine ⟨memLp_iff.mpr (hbound.trans_lt ?_), hbound⟩
  rw [← hi]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top hI.eLpNorm_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hX.eLpNorm_lt_top hY.eLpNorm_lt_top) hZ.eLpNorm_lt_top))

end SpontaneousStochasticity.Energy
