module

public import SpontaneousStochasticity.Frozen.Defs.IsStrongMarkovPathFamily
public import MarkovProcess.Lifetime.ExitTime
import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Weighted restart at a deterministic time before exit -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {d : ℕ}

open Classical in
/-- The expected value of a bounded shifted observable can be replaced by its
restart expectation, with any bounded present-state multiplier and strict survival. -/
theorem integral_viscous_restart_before_exit {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    {U : Set (Vec d)} (hU : IsOpen U) (x : Vec d) (t : NNReal)
    {F : ContinuousPath (Vec d) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ w, ‖F w‖ ≤ C)
    {g : Vec d → ℝ} (hg : Measurable g) {D : ℝ} (hD : ∀ y, ‖g y‖ ≤ D) :
    (∫ w, if (t : ℝ≥0∞) < ContinuousPath.exitTime U w then
      g (w t) * F (ContinuousPath.shift t w) else 0 ∂(L x).toMeasure) =
    ∫ w, if (t : ℝ≥0∞) < ContinuousPath.exitTime U w then
      g (w t) * (∫ v, F v ∂(L (w t)).toMeasure) else 0 ∂(L x).toMeasure := by
  let μ := (L x).toMeasure
  let S := {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}
  let κ : Kernel (Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun y ↦ (L y).toMeasure, measurable_subtype_coe.comp hM.1⟩
  let κt := κ.comap (ContinuousPath.coordinateProcess t)
    (ContinuousPath.measurable_coordinateProcess t)
  have hκt (w : ContinuousPath (Vec d)) : κt w = (L (w t)).toMeasure := rfl
  let : IsMarkovKernel κ := ⟨fun y ↦ (L y).prop⟩
  have hm := ContinuousPath.canonicalFiltration.le (Ω := ContinuousPath (Vec d)) t
  have hS : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t] S :=
    ContinuousPath.measurableSet_lt_exitTime_canonicalFiltration U hU t
  have hJoint (A : Set (ContinuousPath (Vec d))) (hA : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t] A) :
      (μ.restrict (A ∩ S)).map (ContinuousPath.shift t) = κt ∘ₘ (μ.restrict (A ∩ S)) := by
    have e := hM.2.2.2.2 x (fun _ ↦ (t : WithTop NNReal))
      (isStoppingTime_const _ _) (A ∩ S) (by
        rw [IsStoppingTime.measurableSpace_const]
        exact hA.inter hS)
    rw [Measure.comp_eq_comp_const_apply, Kernel.comp_apply, Kernel.const_apply]
    simpa only [WithTop.coe_lt_top, ofPred_true, inter_univ, WithTop.untopD_coe,
      show (⇑κt) = fun w ↦ (L (w t)).toMeasure from funext hκt] using e
  have hFexp : StronglyMeasurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t] (fun w ↦ ∫ v, F v ∂κt w) :=
    (hF.stronglyMeasurable.integral_kernel (κ := κ)).comp_measurable
      (ContinuousPath.measurable_coordinateProcess_canonicalFiltration t)
  have he := StoppingTime.condExp_indicator_ae_eq_integral_kernel_of_restrict_map μ κt
    (ContinuousPath.shift t) (ContinuousPath.measurable_shift_fixed t) hm S hS
    hJoint F hF.stronglyMeasurable hFexp C hC
  let a := S.indicator (fun w ↦ F (ContinuousPath.shift t w))
  let b := S.indicator (fun w ↦ ∫ v, F v ∂κt w)
  let G (w : ContinuousPath (Vec d)) := g (w t)
  have ha : Integrable a μ := by
    refine Integrable.of_bound
      (((hF.comp (ContinuousPath.measurable_shift_fixed t)).indicator
        (hm S hS)).aestronglyMeasurable) (max C 0) (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ∈ S
    · rw [show a w = F (ContinuousPath.shift t w) from indicator_of_mem hw _]
      exact (hC _).trans (le_max_left _ _)
    · rw [show a w = 0 from indicator_of_notMem hw _, norm_zero]
      exact le_max_right _ _
  have hG : StronglyMeasurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t] G :=
    (hg.comp (ContinuousPath.measurable_coordinateProcess_canonicalFiltration t)).stronglyMeasurable
  have hp := condExp_stronglyMeasurable_mul_of_bound hm hG ha D
    (ae_of_all μ fun w ↦ hD (w t))
  have hab : μ[G * a | ContinuousPath.canonicalFiltration (alpha := Vec d) t] =ᵐ[μ] G * b :=
    hp.trans (he.mono fun w hw ↦ congrArg (G w * ·) hw)
  have hInt : (∫ w, G w * a w ∂μ) = ∫ w, G w * b w ∂μ :=
    (integral_condExp hm).symm.trans (integral_congr_ae hab)
  simpa only [G, a, b, S, indicator, mem_ofPred_eq, mul_ite, mul_zero, hκt] using hInt

end SpontaneousStochasticity.Viscous
