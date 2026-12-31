module

public import QuenchedIntermittency.Frozen.Defs.annulusError
public import Mathlib.Probability.Independence.Basic
import QuenchedIntermittency.Ext.Upd.Annulus.Cutoff
import QuenchedIntermittency.Ext.Upd.Annulus.Law
import AnomalousScaling.Exports.ABKTheoremBP3
import AnomalousScaling.Prelim.HomogDet.Transport
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Independence of separated annuli

Lemma 10.6(iv), `sections/10-bounded.tex:84,93`. Each annulus reads cutoffs through its own outer
index minus three. ABK26's local sigma-fields give independence for these varying cutoff levels.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4 Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Proportion
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem annulusError_cutoff_measurable (M : ABKModel d) (ι : ℤ) :
    Measurable[Cutoff.cutoffSampleLocalSigma M (ι - 3) (Probability.annulusRegion d ι)]
      (fun ω : Cutoff.CutoffSample d ↦ annulusError M ι 0 ω.val) := by
  let : MeasurableSpace (Cutoff.CutoffSample d) :=
    Cutoff.cutoffSampleLocalSigma M (ι - 3) (Probability.annulusRegion d ι)
  simp only [annulusError, zero_add]
  refine Measurable.tsum fun j ↦ measurable_const.mul (Measurable.iSup fun y ↦
    Measurable.iSup fun hy ↦ ENNReal.measurable_ofReal.comp ?_)
  let n : ℤ := ι - 1 - j
  change latticePt n y ∈ _ at hy
  have hpt : latticePt n y = triadicLatticePoint n y := rfl
  have hy' : y ∈ latticeAnnulusSet d n ι (ι - 1) := by
    simpa only [latticeAnnulusSet, Set.mem_ofPred_eq, cube_zero_eq, hpt] using hy
  have hsub := cubeSet_latticeCube_subset_annulusRegion (by dsimp [n]; lia) hy'
  let s : {s : ℝ // 0 < s} := ⟨1 / 32, by norm_num⟩
  have hl := measurable_errorAtomSq_local M n s y (m := ι - 3) (by dsimp [n]; lia) hsub
  have hloc : Measurable fun ω ↦ Real.sqrt (errorAtomSq M n s (triadicLatticePoint n y) ω) :=
    Real.continuous_sqrt.measurable.comp hl
  apply measurable_cutoffSampleLocalSigma_of_ae_eq M (ι - 3) (Probability.annulusRegion d ι) hloc
  filter_upwards [boundedCellError_ae_cutoffObservable M (latticePt n y) n] with ω hω
  rw [hω]
  exact (Real.sqrt_sq (annularErrorObservable_nonneg M n s _)).symm

/-- Lemma 10.6(iv) with the logarithmic separation. -/
theorem annulusError_independent (M : ABKModel d) :
    ∀ S : Finset ℤ, (∀ ι ∈ S, ∀ ι' ∈ S, ι < ι' →
        ⌈Real.logb 3 (9 * Real.sqrt d + 6)⌉ ≤ ι' - ι) →
      iIndepFun (fun (ι : S) (ω : ℤ → ShellField d) ↦ annulusError M ι 0 ω) M.P.toMeasure := by
  intro S hgap
  classical
  have hsep {i i' : S} (hi : (i : ℤ) < i') :
      Probability.SeparatedBy (Real.sqrt d * (3 : ℝ) ^ (min ((i' : ℤ) - 3) ((i : ℤ) - 3)))
        (Probability.annulusRegion d i') (Probability.annulusRegion d i) := by
    apply Probability.separatedBy_annulusRegion_of_lt hi
    have hc := (Int.le_ceil (Real.logb 3 (9 * Real.sqrt d + 6))).trans
      (show (⌈Real.logb 3 (9 * Real.sqrt d + 6)⌉ : ℝ) ≤ ((i' : ℤ) - (i : ℤ) : ℤ) from
        by exact_mod_cast hgap i i.property i' i'.property hi)
    have hpow := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 3)
      (by positivity : 0 < 9 * Real.sqrt d + 6)).1 hc
    rw [Real.rpow_intCast] at hpow
    refine le_trans ?_ hpow
    norm_num
    linarith only [Real.sqrt_nonneg (d : ℝ)]
  have hs := Probability.iIndep_cutoffSampleLocalSigma_of_varyingLevel M
    (fun i : S ↦ (i : ℤ) - 3) (fun i ↦ Probability.measurableSet_annulusRegion d (i : ℤ))
    (fun i i' hne ↦ ?_)
  · let f (i : S) := annulusError M i 0
    have hi : iIndepFun (fun i (ω : Cutoff.CutoffSample d) ↦ f i ω.val)
        (Cutoff.cutoffSampleLaw M).toMeasure := by
      rw [iIndepFun_iff_iIndep]
      exact iIndep_of_iIndep_of_le hs (fun i ↦ (annulusError_cutoff_measurable M i).comap_le)
    have hm (i : S) : Measurable (f i) := measurable_annulusError M i 0
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hm i).aemeasurable),
      ← Cutoff.map_cutoffSampleLaw_val M, Measure.map_map (Measurable.of_eval hm) measurable_subtype_coe]
    simp_rw [Measure.map_map (hm _) measurable_subtype_coe]
    exact hi.map_fun_eq_pi_map (fun i ↦ ((hm i).comp measurable_subtype_coe).aemeasurable)
  · rcases lt_or_gt_of_ne (show (i : ℤ) ≠ (i' : ℤ) from
      fun he ↦ hne (Subtype.ext he)) with hi | hi
    · simpa only [min_comm ((i' : ℤ) - 3) ((i : ℤ) - 3)] using (hsep hi).symm
    · exact hsep hi

end QuenchedIntermittency
