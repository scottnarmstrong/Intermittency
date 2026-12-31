module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Probability.Independence.Basic
import MatrixChaos.Composition.Moments.Freeze
import MatrixChaos.Common.RandomPoint.Freezing
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # One step of a recursion with a centred independent coefficient

If `a : Ω → E →L E` is centred, independent of `𝒢`, with `E‖a‖² ≤ c`, and `Y` is `𝒢`-measurable
in `L²`, then `a Y` is in `L²`, conditionally centred, with conditional second moment `≤ c |Y|²`
(`sections/07-pf-composition.tex:68`: the step of the Gronwall estimate).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

private theorem coupleCoeff_sq_le {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) {r : ℝ}
    (hr : 0 ≤ r) (h : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal r) :
    Integrable (fun ω => ‖f ω‖ ^ 2) P ∧ ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ r := by
  have e : ∀ ω, ENNReal.ofReal (‖f ω‖ ^ 2) = ‖f ω‖ₑ ^ 2 := fun ω => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hi : Integrable (fun ω => ‖f ω‖ ^ 2) P :=
    ⟨(hf.norm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => by positivity)).2
        (by simp only [e]; exact h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hr, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun ω => by positivity)]
  simpa only [e] using h

variable [IsProbabilityMeasure P]

/-- **A step of the recursion.** See the module docstring. -/
theorem coupleCoeff_apply (h𝒢 : 𝒢 ≤ mΩ)
    {a : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (ham : Measurable a)
    (hind : Indep (MeasurableSpace.comap a inferInstance) 𝒢 P) (hint : Integrable a P)
    (hcen : ∫ ω, a ω ∂P = 0) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∫⁻ ω, ‖a ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal c)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : Measurable[𝒢] Y) (hYL : MemLp Y 2 P) :
    MemLp (fun ω => a ω (Y ω)) 2 P ∧ P[fun ω => a ω (Y ω) | 𝒢] =ᵐ[P] 0 ∧
      P[fun ω => ‖a ω (Y ω)‖ ^ 2 | 𝒢] ≤ᵐ[P] (fun ω => c * ‖Y ω‖ ^ 2) ∧
      ∫ ω, ‖a ω (Y ω)‖ ^ 2 ∂P ≤ c * ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
  have hAc : ∀ ω, Continuous fun y => a ω y := fun ω => (a ω).continuous
  have hAm : ∀ y, Measurable fun ω => a ω y := fun y =>
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) y).continuous.measurable.comp ham
  have hind' : Indep (⨆ y, MeasurableSpace.comap (fun ω => a ω y) inferInstance) 𝒢 P := by
    refine indep_of_indep_of_le_left hind (iSup_le fun y => ?_)
    have : (fun ω => a ω y) =
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) y) ∘ a := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) y).continuous.measurable.comap_le
  have hY' : Measurable Y := hY.mono h𝒢 le_rfl
  have hAY : Measurable fun ω => a ω (Y ω) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun y ω => a ω y) hAc hAm).comp
      (hY'.prodMk measurable_id)
  -- the field at a fixed point
  have hfixL : ∀ y, ∫⁻ ω, ‖a ω y‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (c * ‖y‖ ^ 2) := fun y =>
    calc ∫⁻ ω, ‖a ω y‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖a ω‖ₑ ^ 2 * ‖y‖ₑ ^ 2 ∂P := lintegral_mono fun ω => by
          rw [← mul_pow]
          exact pow_le_pow_left' (ContinuousLinearMap.le_opENorm _ _) 2
      _ = (∫⁻ ω, ‖a ω‖ₑ ^ 2 ∂P) * ‖y‖ₑ ^ 2 := lintegral_mul_const' _ _ (by simp)
      _ ≤ ENNReal.ofReal c * ‖y‖ₑ ^ 2 := by gcongr
      _ = ENNReal.ofReal (c * ‖y‖ ^ 2) := by
          rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hYsq : Integrable (fun ω => c * ‖Y ω‖ ^ 2) P :=
    (hYL.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul c
  have hlint : ∫⁻ ω, ‖a ω (Y ω)‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ENNReal.ofReal (c * ‖Y ω‖ ^ 2) ∂P := by
    simpa using randomPoint_lintegral_enorm_pow_le (P := P) h𝒢 hAc hAm hind' (m := 2)
      (w := fun y => ENNReal.ofReal (c * ‖y‖ ^ 2)) hfixL hY (H := 1) measurable_const
  have e : ∀ ω, ENNReal.ofReal (‖a ω (Y ω)‖ ^ 2) = ‖a ω (Y ω)‖ₑ ^ 2 := fun ω => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hint₁ : Integrable (fun ω => ‖a ω (Y ω)‖ ^ 2) P :=
    ⟨(hAY.norm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => by positivity)).2
        (by simp only [e]; exact hlint.trans_lt (by
          rw [← ofReal_integral_eq_lintegral_ofReal hYsq (ae_of_all _ fun ω => by positivity)]
          exact ENNReal.ofReal_lt_top))⟩
  have hmem : MemLp (fun ω => a ω (Y ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm hAY.aestronglyMeasurable).2 hint₁
  have hcond : P[fun ω => ‖a ω (Y ω)‖ ^ 2 | 𝒢] ≤ᵐ[P] (fun ω => c * ‖Y ω‖ ^ 2) := by
    filter_upwards [condExp_comp_randomPoint (P := P) h𝒢 hAc hAm hind' hY
      (h := fun _ g => ‖g‖ ^ 2) (continuous_snd.norm.pow 2) hint₁] with ω hω
    exact hω.trans_le (coupleCoeff_sq_le (hAm (Y ω)) (by positivity) (hfixL (Y ω))).2
  refine ⟨hmem, ?_, hcond, ?_⟩
  · have hco : ∀ i : Fin d, ∀ᵐ ω ∂P, (P[fun ω => a ω (Y ω) | 𝒢] ω) i = 0 := fun i => by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (m := 𝒢)
        (hmem.integrable one_le_two)
      have hA : ∀ y, Integrable (fun ω => a ω y) P := fun y =>
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) y).integrable_comp hint
      have h2 := randomPoint_condExp_clm_eq_zero (P := P) h𝒢 hAc hAm hind' hA
        (fun y => (ContinuousLinearMap.integral_comp_comm
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) y) hint).trans
          (by rw [hcen, map_zero])) hY
        (h := fun _ => EuclideanSpace.proj (𝕜 := ℝ) i) continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hmem.integrable one_le_two))
      filter_upwards [h1, h2] with ω e₁ e₂
      exact e₁.trans e₂
    filter_upwards [ae_all_iff.2 hco] with ω hω
    exact PiLp.ext hω
  · rw [← integral_condExp (μ := P) (f := fun ω => ‖a ω (Y ω)‖ ^ 2) h𝒢, ← integral_const_mul]
    exact integral_mono_ae integrable_condExp (hYsq) hcond

end MatrixChaos
