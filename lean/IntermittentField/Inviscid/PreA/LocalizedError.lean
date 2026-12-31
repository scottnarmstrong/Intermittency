module

public import IntermittentField.Inviscid.Bridge.Diffusivity
public import SpontaneousStochasticity.Localexit.ComparisonTests
public import SpontaneousStochasticity.Shell.Actions

/-! # The localized homogenization error for the adjoint coefficient -/

public section

open MeasureTheory Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Homogenization SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The ABK localized error on the unit cube, evaluated on the negated shells. It is
extended by infinity outside the convergence carrier. -/
@[expose] noncomputable def ivpre_E (M : ABKModel d) (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  Function.extend (Subtype.val : Cutoff.CutoffSample d → Cutoff.ShellSeq d)
    (localizedError { M with nu := ν.1, nu_pos := ν.2 } 0 0) (fun _ ↦ ⊤)
    (ShellField.negateSequence ω)

private theorem measurable_cutoffSample_val :
    MeasurableEmbedding (Subtype.val : Cutoff.CutoffSample d → Cutoff.ShellSeq d) :=
  MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)

/-- The localized adjoint error is measurable on the shell space. -/
theorem ivpre_measurable_E (M : ABKModel d) (ν : {v : ℝ // 0 < v}) :
    Measurable (ivpre_E M ν) :=
  (measurable_cutoffSample_val.measurable_extend
    (measurable_localizedError { M with nu := ν.1, nu_pos := ν.2 } 0 0)
    measurable_const).comp ShellField.measurable_negateSequence

/-- Negating the shells and restricting to the convergence carrier preserve the law in the
moment calculation for the localized error. -/
theorem ivpre_lintegral_E_rpow (M : ABKModel d) {γ cstar : ℝ}
    (hP : ShellLaw d γ cstar M.P) (ν : {v : ℝ // 0 < v}) (q : ℝ) :
    (∫⁻ ω, ivpre_E M ν ω ^ q ∂M.P.toMeasure) =
      ∫⁻ ω, localizedError { M with nu := ν.1, nu_pos := ν.2 } 0 0 ω ^ q
        ∂(Cutoff.cutoffSampleLaw { M with nu := ν.1, nu_pos := ν.2 }).toMeasure := by
  let Mν := { M with nu := ν.1, nu_pos := ν.2 }
  let f : Cutoff.ShellSeq d → ℝ≥0∞ := Function.extend
    (Subtype.val : Cutoff.CutoffSample d → Cutoff.ShellSeq d) (localizedError Mν 0 0) (fun _ ↦ ⊤)
  have hf : Measurable f := measurable_cutoffSample_val.measurable_extend
    (measurable_localizedError Mν 0 0) measurable_const
  change (∫⁻ ω, f (ShellField.negateSequence ω) ^ q ∂M.P.toMeasure) = _
  rw [(Shell.measurePreserving_negate hP).lintegral_comp (hf.pow_const q)]
  change (∫⁻ ω, f ω ^ q ∂Mν.P.toMeasure) = _
  rw [← Cutoff.map_cutoffSampleLaw_val Mν, measurable_cutoffSample_val.lintegral_map]
  apply lintegral_congr
  intro ω
  rw [show f ω.val = localizedError Mν 0 0 ω from
    measurable_cutoffSample_val.injective.extend_apply _ _ _]

end IntermittentField
