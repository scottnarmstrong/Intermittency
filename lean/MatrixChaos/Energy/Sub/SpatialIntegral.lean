module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex
import MatrixChaos.Common.FieldLaw.Field

/-! Moments and conditional means of spatial integrals. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos.Energy

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S} [IsFiniteMeasure μ]

private theorem abs_integral_rpow_le {u : S → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hu : Integrable u μ) (huq : Integrable (fun x => |u x| ^ q) μ) :
    |∫ x, u x ∂μ| ^ q ≤ (μ.real univ) ^ (q - 1) * ∫ x, |u x| ^ q ∂μ := by
  by_cases hμ : μ = 0
  · simp [hμ, Real.zero_rpow (by linarith : q ≠ 0)]
  have hn : μ univ ≠ 0 := fun h => hμ (Measure.measure_univ_eq_zero.mp h)
  have hn' : 0 < μ.real univ := ENNReal.toReal_pos hn (measure_ne_top μ _)
  let : NeZero μ := ⟨hμ⟩
  have h := (convexOn_rpow hq).map_average_le
    (Real.continuous_rpow_const (by linarith : 0 ≤ q)).continuousOn isClosed_Ici
    (.of_forall fun x => show 0 ≤ |u x| from abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hu.norm)
    huq
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul] at h
  change ((μ.real univ)⁻¹ * ∫ x, |u x| ∂μ) ^ q ≤ (μ.real univ)⁻¹ * ∫ x, |u x| ^ q ∂μ at h
  have hI : 0 ≤ ∫ x, |u x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  rw [Real.mul_rpow (inv_nonneg.mpr hn'.le) hI, Real.inv_rpow hn'.le] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hn'.le q)
  rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hn' _).ne', one_mul,
    ← mul_assoc, ← div_eq_mul_inv, ← Real.rpow_sub_one hn'.ne'] at h'
  exact (Real.rpow_le_rpow (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm u)
    (by linarith)).trans h'

/-- The spatial integral of an L^q field over a finite measure space has an L^q moment. -/
theorem memLp_spatialIntegral {D : Ω → S → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hD : Measurable (Function.uncurry D))
    (hLp : MemLp (Function.uncurry D) (ENNReal.ofReal q) (P.prod μ)) :
    MemLp (fun ω => ∫ x, D ω x ∂μ) (ENNReal.ofReal q) P ∧
      (∫ ω, |∫ x, D ω x ∂μ| ^ q ∂P) ≤
        (μ.real univ) ^ (q - 1) * ∫ x, (∫ ω, |D ω x| ^ q ∂P) ∂μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp0 : ENNReal.ofReal q ≠ 0 := by simp [hq0]
  have hI : Integrable (Function.uncurry D) (P.prod μ) := hLp.integrable (by simpa using hq)
  have hQ : Integrable (fun p : Ω × S => |D p.1 p.2| ^ q) (P.prod μ) := by
    simpa only [Function.uncurry, Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      hLp.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hJ : ∀ᵐ ω ∂P, |∫ x, D ω x ∂μ| ^ q ≤
      (μ.real univ) ^ (q - 1) * ∫ x, |D ω x| ^ q ∂μ := by
    filter_upwards [hI.prod_right_ae, hQ.prod_right_ae] with ω hi hqi
    exact abs_integral_rpow_le hq hi hqi
  have hR := hQ.integral_prod_left.const_mul ((μ.real univ) ^ (q - 1))
  have hm := hD.stronglyMeasurable.integral_prod_right' (ν := μ)
  have hmoment : Integrable (fun ω => |∫ x, D ω x ∂μ| ^ q) P := by
    refine hR.mono' ((Real.continuous_rpow_const hq0.le).comp continuous_abs
      |>.comp_aestronglyMeasurable hm.aestronglyMeasurable) ?_
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hJ
  refine ⟨(integrable_norm_rpow_iff hm.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top).1 ?_, ?_⟩
  · simpa only [Function.uncurry, Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using hmoment
  · calc
      _ ≤ ∫ ω, (μ.real univ) ^ (q - 1) * ∫ x, |D ω x| ^ q ∂μ ∂P :=
        integral_mono_ae hmoment hR hJ
      _ = _ := by
        rw [integral_const_mul, integral_integral_swap hQ]

/-- Joint measurability and measurability of each spatial section for a smaller sigma-algebra
give almost-everywhere measurability of the spatial integral for that sigma-algebra. -/
theorem aestronglyMeasurable_spatialIntegral {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {D : Ω → S → ℝ} (hD : Measurable[mΩ.prod inferInstance] (Function.uncurry D))
    (hsec : ∀ x, Measurable[m] fun ω => D ω x) :
    AEStronglyMeasurable[m] (fun ω => ∫ x, D ω x ∂μ) P := by
  let _ : MeasurableSpace Ω := mΩ
  obtain ⟨V, hVm, hV⟩ := exists_measurable_prod_ae_eq (P := P) hm μ hD hsec
  refine ⟨fun ω => ∫ x, V ω x ∂μ, ?_, hV.mono fun ω hω => ?_⟩
  · exact @StronglyMeasurable.integral_prod_right' Ω S ℝ m _ μ _ _ _ _
      hVm.stronglyMeasurable
  · exact integral_congr_ae (Filter.EventuallyEq.symm hω)

/-- If each section has conditional mean zero, so does its spatial integral. -/
theorem condExp_spatialIntegral_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {D : Ω → S → ℝ} (hD : Integrable (Function.uncurry D) (@Measure.prod Ω S mΩ _ P μ))
    (hsec : ∀ᵐ x ∂μ, P[(fun ω => D ω x) | m] =ᵐ[P] 0) :
    P[(fun ω => ∫ x, D ω x ∂μ) | m] =ᵐ[P] 0 := by
  let _ : MeasurableSpace Ω := mΩ
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hD.integral_prod_left
    (fun s _ _ => (integrable_zero Ω ℝ P).integrableOn) (fun s hs _ => ?_)
    aestronglyMeasurable_zero).symm
  have hsub : Integrable (Function.uncurry D) ((P.restrict s).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hD.integrableOn
  change (∫ _ : Ω, (0 : ℝ) ∂P.restrict s) = ∫ ω in s, (∫ x, D ω x ∂μ) ∂P
  rw [integral_zero, integral_integral_swap hsub]
  symm
  rw [← integral_zero S ℝ]
  refine integral_congr_ae ?_
  filter_upwards [hD.prod_left_ae, hsec] with x hx hx'
  change Integrable (fun ω => D ω x) P at hx
  rw [← setIntegral_condExp hm hx hs]
  simpa only [Pi.zero_apply, integral_zero] using
    integral_congr_ae (ae_mono Measure.restrict_le_self hx')

end MatrixChaos.Energy
