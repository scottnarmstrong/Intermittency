module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import LagrangianIntermittency.PathMoments.NearTwo.Choices

/-!
# The bad event and the expectation of `I` (`sections/08-two.tex:60–72`, `76–81`)

`ljnear_bad_le` is the union bound `e.two.bad` over the grid. `ljnear_expectation` is
`e.two.final` followed by the last lines of the proof of Theorem 3.5: from the two bounds on `I`
outside the bad event `B`, with `E Δ ≤ η/32`, `‖Y‖_{L²} ≤ 2` and `P[B] ≤ (η/(32N))²`, one gets
`|E I − 2| ≤ η`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency.PathMoments

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The union bound** (`e.two.bad`) over a finite grid of random thresholds. -/
theorem ljnear_bad_le {ι : Type*} (G : Finset ι) (Ξ : ι → Ω → ℝ) (s : ℝ) {b c : ℝ}
    (htail : ∀ z ∈ G, μ {ω | s < Ξ z ω} ≤ ENNReal.ofReal b) (h : G.card * b ≤ c) :
    μ (⋃ z ∈ G, {ω | s < Ξ z ω}) ≤ ENNReal.ofReal c := by
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ htail).trans ?_)
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- Cauchy–Schwarz on the bad event: `∫_B Y ≤ ‖Y‖_{L²} P[B]^{1/2} ≤ 2β`. -/
private theorem ljnear_setIntegral_le [IsProbabilityMeasure μ] {Y : Ω → ℝ} {B : Set Ω} {β : ℝ}
    (hβ : 0 ≤ β) (hYm : AEMeasurable Y μ) (hY0 : ∀ ω, 0 ≤ Y ω) (hY2 : eLpNorm Y 2 μ ≤ 2)
    (hμB : μ B ≤ ENNReal.ofReal (β ^ 2)) : ∫ ω in B, Y ω ∂μ ≤ 2 * β := by
  have hm : AEStronglyMeasurable Y (μ.restrict B) := hYm.aestronglyMeasurable.restrict
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hY0) hm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have e (ω) : ENNReal.ofReal (Y ω) = ‖Y ω‖ₑ := (Real.enorm_of_nonneg (hY0 ω)).symm
  simp only [e]
  rw [← eLpNorm_one_eq_lintegral_enorm hm, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hm).trans
    (mul_le_mul' ((eLpNorm_mono_measure Y Measure.restrict_le_self).trans hY2) ?_)
  rw [Measure.restrict_apply_univ]
  refine (ENNReal.rpow_le_rpow hμB (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)]
  congr 1
  rw [show (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast hβ two_ne_zero]

/-- **`e.two.final` and the conclusion** (08:70–81): `|E I − 2| ≤ η`. -/
theorem ljnear_expectation [IsProbabilityMeasure μ] {I X Y : Ω → ℝ} {B : Set Ω}
    (hB : MeasurableSet B) {a b δ η N : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hN : 1 ≤ N)
    (ha0 : 0 ≤ a) (ha : a ≤ 1 + η / 16) (hb : 1 - η / 16 ≤ b) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ η / (32 * N)) (hIm : AEStronglyMeasurable I μ) (hI0 : ∀ ω, 0 ≤ I ω)
    (hIY : ∀ᵐ ω ∂μ, I ω ≤ 2 * N * Y ω) (hXm : AEMeasurable X μ) (hX0 : ∀ ω, 0 ≤ X ω)
    (hX : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ ENNReal.ofReal (η / 32))
    (hYm : AEMeasurable Y μ) (hY0 : ∀ ω, 0 ≤ Y ω) (hY2 : eLpNorm Y 2 μ ≤ 2)
    (hμB : μ B ≤ ENNReal.ofReal ((η / (32 * N)) ^ 2))
    (hgood : ∀ᵐ ω ∂μ, ω ∉ B →
      I ω ≤ 2 * a * (1 + X ω) + 2 * N * δ * Y ω ∧ 2 * (1 - δ) * b * (1 - X ω) ≤ I ω) :
    |∫ ω, I ω ∂μ - 2| ≤ η := by
  have hN0 : 0 < N := one_pos.trans_le hN
  have hβ0 : 0 ≤ η / (32 * N) := by positivity
  have hδ1 : δ ≤ 1 := hδ.trans (by
    rw [div_le_one (by positivity)]
    linarith)
  have hb0 : 0 ≤ b := (by linarith : (0 : ℝ) ≤ 1 - η / 16).trans hb
  have hYL : MemLp Y 2 μ := hY2.trans_lt (by norm_num)
  have hYi : Integrable Y μ := hYL.integrable one_le_two
  have hXi : Integrable X μ :=
    (lintegral_ofReal_ne_top_iff_integrable hXm.aestronglyMeasurable (ae_of_all _ hX0)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX)
  have hIi : Integrable I μ := by
    refine (hYi.const_mul (2 * N)).mono' hIm (hIY.mono fun ω hω ↦ ?_)
    rwa [Real.norm_of_nonneg (hI0 ω)]
  have hXle : ∫ ω, X ω ∂μ ≤ η / 32 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hX0) hXm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hX
  have hYle : ∫ ω, Y ω ∂μ ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hY0) hYm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_two ?_
    have e (ω) : ENNReal.ofReal (Y ω) = ‖Y ω‖ₑ := (Real.enorm_of_nonneg (hY0 ω)).symm
    simp only [e]
    rw [← eLpNorm_one_eq_lintegral_enorm hYm.aestronglyMeasurable, ENNReal.ofReal_ofNat]
    exact (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans hY2
  have hqle : ∫ ω, B.indicator Y ω ∂μ ≤ 2 * (η / (32 * N)) := by
    rw [integral_indicator hB]
    exact ljnear_setIntegral_le hβ0 hYm hY0 hY2 hμB
  have hple : μ.real B ≤ (η / (32 * N)) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hμB
  have hupper : ∫ ω, I ω ∂μ ≤ 2 * a * (1 + ∫ ω, X ω ∂μ) + 2 * N * δ * ∫ ω, Y ω ∂μ +
      2 * N * ∫ ω, B.indicator Y ω ∂μ := by
    have i1 : Integrable (fun ω ↦ 2 * a * (1 + X ω)) μ :=
      ((integrable_const (1 : ℝ)).add hXi).const_mul _
    have i2 : Integrable (fun ω ↦ 2 * N * δ * Y ω) μ := hYi.const_mul _
    have i3 : Integrable (fun ω ↦ 2 * N * B.indicator Y ω) μ := (hYi.indicator hB).const_mul _
    have i12 : Integrable (fun ω ↦ 2 * a * (1 + X ω) + 2 * N * δ * Y ω) μ := i1.add i2
    refine (integral_mono_ae (g := fun ω ↦ 2 * a * (1 + X ω) + 2 * N * δ * Y ω +
      2 * N * B.indicator Y ω) hIi (i12.add i3) ?_).trans_eq ?_
    · filter_upwards [hgood, hIY] with ω hω hω'
      by_cases hωB : ω ∈ B
      · have hX1 : 0 ≤ 2 * a * (1 + X ω) :=
          mul_nonneg (mul_nonneg zero_le_two ha0) (add_nonneg zero_le_one (hX0 ω))
        have hY1 : 0 ≤ 2 * N * δ * Y ω :=
          mul_nonneg (mul_nonneg (by positivity) hδ0) (hY0 ω)
        rw [Set.indicator_of_mem hωB]
        linarith
      · rw [Set.indicator_of_notMem hωB, mul_zero, add_zero]
        exact (hω hωB).1
    · rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_add (integrable_const _) hXi, integral_const, probReal_univ,
        one_smul]
  have hlower : 2 * (1 - δ) * b * (1 - μ.real B - ∫ ω, X ω ∂μ) ≤ ∫ ω, I ω ∂μ := by
    have hc : 0 ≤ 2 * (1 - δ) * b := mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 hδ1)) hb0
    have i1 : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hB
    have i01 : Integrable (fun ω ↦ 1 - B.indicator (1 : Ω → ℝ) ω) μ := (integrable_const (1 : ℝ)).sub i1
    have i2 : Integrable (fun ω ↦ 1 - B.indicator (1 : Ω → ℝ) ω - X ω) μ := i01.sub hXi
    refine le_of_eq_of_le ?_ (integral_mono_ae (i2.const_mul (2 * (1 - δ) * b)) hIi ?_)
    · rw [integral_const_mul, integral_sub i01 hXi, integral_sub (integrable_const _) i1,
        integral_indicator_one hB, integral_const, probReal_univ, one_smul]
    · filter_upwards [hgood] with ω hω
      by_cases hωB : ω ∈ B
      · rw [Set.indicator_of_mem hωB, Pi.one_apply, sub_self, zero_sub]
        exact (mul_nonpos_of_nonneg_of_nonpos hc (neg_nonpos.2 (hX0 ω))).trans (hI0 ω)
      · rw [Set.indicator_of_notMem hωB, sub_zero]
        exact (hω hωB).2
  exact ljnear_arith hη hη1 hN ha0 ha hb (integral_nonneg hX0) hXle hYle hqle hple hδ0 hδ
    hupper hlower

end LagrangianIntermittency.PathMoments
