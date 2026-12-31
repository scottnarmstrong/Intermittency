module

public import SpontaneousStochasticity.CoarseObservables.Model
public import SpontaneousStochasticity.Frozen.Defs.OmegaReg
public import SpontaneousStochasticity.Frozen.Defs.SignInvariant
public import Algsuperdiff.Section5.Field.Carrier
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Model.OmegaReg.Invariance
import SpontaneousStochasticity.Shell.Actions

/-!
# The common shell-sample domain for ABK and SS

The same event works before choosing the viscosity, sign, starting point,
or cube. The map from the ABK full-tail carrier recovers the original
shell law.
-/

public section

namespace SpontaneousStochasticity.ABKLawTransfer

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section5.Field MeasureTheory Set
open SpontaneousStochasticity.CoarseObservables

variable {d : ℕ} {gamma cstar : ℝ}

/-- The projection from the full ABK sample to its underlying shell sequence. -/
theorem abkFullSample_measurableEmbedding :
    MeasurableEmbedding (fun ω : FullSample d gamma => ω.1.1) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_lowerTailGoodSet d)).comp
    (MeasurableEmbedding.subtype_coe (measurableSet_fullTailGood d gamma))

/-- The full-sample probability law pushes forward to the model's shell law. -/
theorem abkFullSample_map (M : ABKModel d) :
    Measure.map (fun ω : FullSample d M.gamma => ω.1.1) (fullSampleLaw M).toMeasure =
      M.P.toMeasure := by
  rw [show (fun ω : FullSample d M.gamma => ω.1.1) =
    (Subtype.val : CutoffSample d → _) ∘ (Subtype.val : FullSample d M.gamma → _) from rfl,
    ← Measure.map_map measurable_subtype_coe measurable_subtype_coe,
    map_fullSampleLaw_val, map_cutoffSampleLaw_val]

/-- Shells regular for SS whose two signs both admit a full ABK sample. -/
@[expose] def abkFullRegularEvent (d : ℕ) (gamma : ℝ) : Set (ShellSequence d) :=
  let samples := range (fun ω : FullSample d gamma => ω.1.1)
  OmegaReg d gamma ∩ (samples ∩ ShellField.negateSequence ⁻¹' samples)

theorem abkFullRegularEvent_measurableSet :
    MeasurableSet (abkFullRegularEvent d gamma) :=
  (Model.omegaReg_measurableSet gamma).inter
    (abkFullSample_measurableEmbedding.measurableSet_range.inter
      (ShellField.measurable_negateSequence abkFullSample_measurableEmbedding.measurableSet_range))

theorem abkFullRegularEvent_signInvariant : SignInvariant (abkFullRegularEvent d gamma) := by
  intro j
  have hneg : ShellField.negateSequence (ShellField.negateSequence j) = j := by
    funext n
    apply ShellField.ext
    intro x
    simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]
  simp only [abkFullRegularEvent, mem_inter_iff, mem_preimage, Model.omegaReg_signInvariant j,
    hneg, and_comm]

theorem abkFullRegularEvent_measure_eq_one (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) : P.toMeasure (abkFullRegularEvent d gamma) = 1 := by
  let M := cutoffABKModel P hP ⟨1, zero_lt_one⟩
  let val : FullSample d gamma → ShellSequence d := fun ω => ω.1.1
  have hval : MeasurableEmbedding val := abkFullSample_measurableEmbedding
  have hmap : Measure.map val (fullSampleLaw M).toMeasure = P.toMeasure := abkFullSample_map M
  have hRange : ∀ᵐ j ∂P.toMeasure, j ∈ range val := by
    rw [← hmap]
    exact hval.ae_map_iff.mpr (Filter.Eventually.of_forall fun ω => mem_range_self ω)
  have hNeg := (Shell.measurePreserving_negate hP).quasiMeasurePreserving.ae hRange
  have hReg := (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).mpr
    (Model.omegaReg_measure_eq_one P hP)
  apply (mem_ae_iff_prob_eq_one abkFullRegularEvent_measurableSet).mp
  filter_upwards [hReg, hRange, hNeg] with j hj hpos hneg
  exact ⟨hj, hpos, hneg⟩

/-- Each regular shell sequence in the ABK range determines a unique native sample. -/
theorem abkFullSample_existsUnique {j : ShellSequence d}
    (hj : j ∈ range (fun ω : FullSample d gamma => ω.1.1)) :
    ∃! ω : FullSample d gamma, ω.1.1 = j := by
  obtain ⟨ω, hω⟩ := hj
  exact ⟨ω, hω, fun ω' hω' =>
    abkFullSample_measurableEmbedding.injective (hω'.trans hω.symm)⟩

end SpontaneousStochasticity.ABKLawTransfer
