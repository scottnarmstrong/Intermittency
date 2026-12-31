module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Probability Hölder for the reinsertion flux -/

public section

namespace SpontaneousStochasticity.Reinsert

open MeasureTheory
open scoped ENNReal

/-- Probability ellipticity moments also bound the square-root factor
used in the flux estimate. -/
theorem reinsertion_sqrt_moment_three {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → ℝ} (hL : MemLp L 3 μ) :
    MemLp (fun ω => ENNReal.ofReal (Real.sqrt (L ω))) 3 μ ∧
      eLpNorm (fun ω => ENNReal.ofReal (Real.sqrt (L ω))) 3 μ ≤ 1 + eLpNorm L 3 μ := by
  let Y : Ω → ℝ := fun ω => 1 + ‖L ω‖
  have hy : MemLp Y 3 μ := (memLp_const (1 : ℝ)).add hL.norm
  have hm := (Real.continuous_sqrt.measurable.comp_aemeasurable hL.aemeasurable).ennreal_ofReal.aestronglyMeasurable
  have h := eLpNorm_mono_enorm_ae (p := 3) hm (g := Y) (Filter.Eventually.of_forall fun x => by
    rw [enorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg (by dsimp only [Y]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [Y]
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have H := Real.le_norm_self (L x)
    nlinarith only [H, norm_nonneg (L x), sq_nonneg ‖L x‖])
  refine ⟨memLp_iff.mpr (h.trans_lt hy.eLpNorm_lt_top), h.trans ?_⟩
  have hsum := eLpNorm_add_le (p := (3 : ℝ≥0∞)) (μ := μ)
    (f := fun _ : Ω => (1 : ℝ)) (g := fun ω => ‖L ω‖) (by norm_num)
  have he : eLpNorm (fun _ : Ω => (1 : ℝ)) 3 μ = 1 := by
    rw [eLpNorm_const _ (by norm_num) (NeZero.ne μ)]
    simp only [enorm_one, measure_univ, ENNReal.one_rpow, mul_one]
  rw [he, eLpNorm_norm _ hL.aestronglyMeasurable] at hsum
  exact hsum

private theorem reinsertion_lintegral_three {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y Z : Ω → ℝ≥0∞} (hX : MemLp X 3 μ) (hY : MemLp Y 3 μ)
    (hZ : MemLp Z 3 μ) :
    (∫⁻ ω, (X * Y * Z) ω ∂μ) ≤ eLpNorm X 3 μ * eLpNorm Y 3 μ * eLpNorm Z 3 μ := by
  have H := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr
    (p := 1) (q := 3 / 2) (r := 3) (by norm_num) (by norm_num) (by norm_num) μ
    (hX.aemeasurable.mul hY.aemeasurable) hZ.aemeasurable
  simp only [ENNReal.rpow_one, one_div_one] at H
  refine H.trans ?_
  have h := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr
    (p := 3 / 2) (q := 3) (r := 3) (by norm_num) (by norm_num) (by norm_num) μ
    hX.aemeasurable hY.aemeasurable
  have hnorm {W : Ω → ℝ≥0∞} (hW : MemLp W 3 μ) :
      eLpNorm W 3 μ = (∫⁻ ω, W ω ^ (3 : ℝ) ∂μ) ^ (1 / (3 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hW.aestronglyMeasurable]
    simp only [enorm_eq_self, ENNReal.toReal_ofNat]
  rw [hnorm hX, hnorm hY, hnorm hZ]
  exact mul_le_mul_left h _

/-- Three third moments bound the expected absolute flux. The pointwise
bound can be supplied on the full-measure regular sample carrier. -/
theorem reinsertion_integral_three_moments {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π μ' μ)
    (f : Ω → ℝ) {X Y Z : Ω' → ℝ≥0∞} (hX : MemLp X 3 μ') (hY : MemLp Y 3 μ')
    (hZ : MemLp Z 3 μ') (A : ℝ≥0∞)
    (hf : ∀ᵐ ω ∂μ', ENNReal.ofReal |f (π ω)| ≤ A * X ω * Y ω * Z ω) :
    ENNReal.ofReal |∫ ω, f ω ∂μ| ≤ A * eLpNorm X 3 μ' * eLpNorm Y 3 μ' * eLpNorm Z 3 μ' := by
  by_cases hi : Integrable f μ
  · have hm' : AEMeasurable π μ' := hπ.measurable.aemeasurable
    have hf' : AEStronglyMeasurable f (Measure.map π μ') := hπ.map_eq.symm ▸ hi.aestronglyMeasurable
    rw [← hπ.map_eq, integral_map hm' hf']
    calc
      _ ≤ ∫⁻ ω, ‖f (π ω)‖ₑ ∂μ' := by
        simpa only [← Real.norm_eq_abs, ofReal_norm] using
          (enorm_integral_le_lintegral_enorm (μ := μ') (fun ω => f (π ω)))
      _ ≤ ∫⁻ ω, A * ((X * Y * Z) ω) ∂μ' := by
        apply lintegral_mono_ae
        exact hf.mono fun ω hw => by simpa only [← ofReal_norm, Real.norm_eq_abs, Pi.mul_apply, mul_assoc] using hw
      _ = A * ∫⁻ ω, (X * Y * Z) ω ∂μ' :=
        lintegral_const_mul'' A ((hX.aemeasurable.mul hY.aemeasurable).mul hZ.aemeasurable)
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_right (reinsertion_lintegral_three hX hY hZ) A
  · rw [integral_undef hi, abs_zero, ENNReal.ofReal_zero]
    exact zero_le

end SpontaneousStochasticity.Reinsert
