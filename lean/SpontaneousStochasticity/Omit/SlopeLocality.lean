module

public import SpontaneousStochasticity.Interfaces.Compare
public import Algsuperdiff.Section3.Cutoff.ShellIndependence
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Assumptions.ShellField.TranslationAction
public import SpontaneousStochasticity.Grad.Realization
import Mathlib.MeasureTheory.Integral.Prod

/-! # Locality of the box slopes in the two-scale expansion -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization MeasureTheory Grad

private theorem omission_shell_translate_measurable {d : ℕ} (I : Set ℤ) :
    @Measurable (ShellSequence d × Vec d) (ShellSequence d)
      (@Prod.instMeasurableSpace _ _ (shellIndexSigma I) inferInstance) (shellIndexSigma I)
      (fun p => ShellField.translateSequence p.2 p.1) := by
  let : MeasurableSpace (ShellSequence d) := shellIndexSigma I
  rw [measurable_iff_comap_le]
  conv_lhs => rw [shellIndexSigma, Algsuperdiff.Probability.indexSigma, MeasurableSpace.comap_iSup]
  refine iSup_le fun k => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hk => ?_
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply Shell.measurable_shellField_iff_eval.2
  intro x
  have hcoord : Measurable (fun p : ShellSequence d × Vec d => p.1 k) :=
    (measurable_shellCoordinate_shellIndexSigma (d := d) hk).comp measurable_fst
  have hm : Measurable (fun p : ShellSequence d × Vec d =>
      p.2 +ᵥ ShellField.valuePath (p.1 k)) :=
    ShellField.measurable_vadd_joint.comp
      (measurable_snd.prodMk (ShellField.measurable_valuePath.comp hcoord))
  have he : Measurable (fun p : ShellSequence d × Vec d =>
      (p.2 +ᵥ ShellField.valuePath (p.1 k)) x) :=
    (continuous_eval_const x).measurable.comp hm
  simpa only [Function.comp_def, ShellField.translateSequence_apply, ShellField.translate_apply,
    ShellField.vadd_apply, ShellField.valuePath] using he

/-- A spatial average of a stationary field can still be computed solely
from the shell indices that determine the field at the origin. -/
theorem omission_shell_average_measurable {d : ℕ} (I : Set ℤ)
    (η : Measure (Vec d)) [SFinite η] (f : ShellSequence d → HilbertVec d)
    (hf : @Measurable _ _ (shellIndexSigma I) _ f) :
    @Measurable _ _ (shellIndexSigma I) _
      (fun ω => ∫ x, f (ShellField.translateSequence x ω) ∂η) := by
  let : MeasurableSpace (ShellSequence d) := shellIndexSigma I
  exact ((hf.comp (omission_shell_translate_measurable I)).stronglyMeasurable.integral_prod_right').measurable

/-- Changing the choice of a stationary field to its shell-measurable version
changes its box average only on a null event. -/
theorem omission_shell_average_congr {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [SFinite η] {f g : ShellSequence d → HilbertVec d}
    (hfg : f =ᵐ[P.toMeasure] g) :
    (fun ω => ∫ x, shellRealization f ω x ∂η) =ᵐ[P.toMeasure]
      fun ω => ∫ x, shellRealization g ω x ∂η := by
  exact (Measure.ae_ae_eq_of_ae_eq_uncurry (ae_shellRealization_congr hP η hfg)).mono
    fun _ he => integral_congr_ae he

end SpontaneousStochasticity.Omit
