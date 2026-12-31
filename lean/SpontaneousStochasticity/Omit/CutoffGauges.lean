module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.CoarseObservables.Model
public import Algsuperdiff.Section3.Cutoff.Law
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Blocks.CutoffMoments
import Algsuperdiff.Section3.Provider.Localization.ResponseTransport
import Algsuperdiff.Section3.Cutoff.Symmetry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Transfer of the base inverse ellipticity to the cutoff sample law -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Provider.Localization
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces.Blocksetup CoarseObservables Blocks
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The cutoff sample law has the original shell law as its projection,
and its samples lie in the regular event almost surely. -/
theorem omission_cutoff_sample_projection (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) :
    let M := cutoffABKModel P hP ν
    MeasurePreserving (Subtype.val : CutoffSample d → ShellSequence d) (cutoffSampleLaw M).toMeasure P.toMeasure ∧
      ∀ᵐ ω : CutoffSample d ∂(cutoffSampleLaw M).toMeasure, ω.1 ∈ OmegaReg d gamma := by
  intro M
  have hmap : MeasurePreserving (Subtype.val : CutoffSample d → ShellSequence d)
      (cutoffSampleLaw M).toMeasure P.toMeasure :=
    ⟨measurable_subtype_coe, map_cutoffSampleLaw_val M⟩
  refine ⟨hmap, hmap.quasiMeasurePreserving.ae ?_⟩
  exact (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).mpr (Model.omegaReg_measure_eq_one P hP)

private theorem omission_cutoff_base_family_ae_eq (hP : ShellLaw d gamma cstar P)
    (hg : 0 < gamma) (ν : {v : ℝ // 0 < v}) (m : ℤ)
    (ω : CutoffSample d) (hω : ω.1 ∈ OmegaReg d gamma) :
    let k := retainedShellSum m ∅ ∅ ω.1
    let a := blockCenteredCoeffFamily ν 0 k (retainedShellSum_skew m ∅ ∅ ω.1) false
    a.AEEq (coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP ν) m ω) := by
  intro k a Q
  change (a.coeffOn Q).toCoeffField =ᵐ[volumeMeasureOn ((cubeDomain Q : Domain d) : Set (Vec d))]
    ((coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP ν) m ω).coeffOn Q).toCoeffField
  refine ae_of_all _ fun x => ?_
  let j : OmegaReg d gamma := ⟨ω.1, hω⟩
  have he : Gauge.cutoffSampleOfOmegaReg hg j = ω := Subtype.ext rfl
  change ν.1 • (1 : Mat d) + k (x + 0) = (coefficientCutoff ν.1 m ω) x
  rw [add_zero, coefficientCutoff_apply]
  congr 1
  change retainedShellSum m ∅ ∅ j.1 x = cutoff m ω x
  rw [retainedShellSum_eq_abk_cutoff hg j m x, he]

/-- Pull the cutoff inverse ellipticity to the ABK sample carrier without
changing its coefficient, its scale, or its effective diffusivity. -/
theorem omission_cutoff_inverse_ellipticity (hP : ShellLaw d gamma cstar P)
    (hg : 0 < gamma) (ν : {v : ℝ // 0 < v}) (m n : ℤ) (p : ℝ≥0∞) (C : ℝ≥0∞)
    (hL : let L := fun ω =>
      let a := blockCenteredCoeffFamily ν 0 (retainedShellSum m ∅ ∅ ω)
        (retainedShellSum_skew m ∅ ∅ ω) false
      (effectiveDiffusivity P hP m ν : ℝ) * (lambdaSq (originCube d n) (1 / 4) (.finite 2) a)⁻¹
      MemLp L p P.toMeasure ∧ eLpNorm L p P.toMeasure ≤ C) :
    let M := cutoffABKModel P hP ν
    let L := fun ω : CutoffSample d => (effectiveDiffusivity P hP m ν : ℝ) * (lambdaSq (originCube d n)
      (1 / 4) (.finite 2) (coefficientCutoffTriadicCoeffFamily M m ω))⁻¹
    MemLp L p (cutoffSampleLaw M).toMeasure ∧ eLpNorm L p (cutoffSampleLaw M).toMeasure ≤ C := by
  intro M L
  let L' := fun ω =>
    let a := blockCenteredCoeffFamily ν 0 (retainedShellSum m ∅ ∅ ω)
      (retainedShellSum_skew m ∅ ∅ ω) false
    (effectiveDiffusivity P hP m ν : ℝ) * (lambdaSq (originCube d n) (1 / 4) (.finite 2) a)⁻¹
  obtain ⟨hmp, hreg⟩ := omission_cutoff_sample_projection hP ν
  have he : L =ᵐ[(cutoffSampleLaw M).toMeasure] L' ∘ Subtype.val := by
    filter_upwards [hreg] with ω hω
    dsimp only [L, L', Function.comp_apply]
    rw [lambdaSq_eq_ofAEEq (omission_cutoff_base_family_ae_eq hP hg ν m ω hω)]
  have heNorm := eLpNorm_comp_measurePreserving (p := p) (g := L') hL.1.aestronglyMeasurable hmp
  rw [← eLpNorm_congr_ae he] at heNorm
  exact ⟨heNorm.trans_lt hL.1.eLpNorm_lt_top, heNorm.le.trans hL.2⟩

end SpontaneousStochasticity.Omit
