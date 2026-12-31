module

public import QuenchedIntermittency.Frozen.Defs.annulusError
public import AnomalousScaling.Exports.LagrangianP2QTail
import QuenchedIntermittency.Ext.Upd.Annulus.Cutoff
import LagrangianIntermittency.ABK5.Translation.Regularity
import AnomalousScaling.Prelim.HomogDet.Transport

/-! # The translated annular series in Lemma 10.7

Identify the half-exponent term after the ABK26 annular decomposition with
the series of the paper's annulus errors at the cell centre.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.MinimalScale Algsuperdiff.Section4.Provider.Proportion
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem annularKickE_ae_eq_annulusError (M : ABKModel d) (z : Vec d) (j : ℤ) :
    (fun ω : Cutoff.CutoffSample d ↦
      annularKickE M ⟨1 / 32, by norm_num⟩ j (Cutoff.translateCutoffSample z ω)) =ᵐ[
        (Cutoff.cutoffSampleLaw M).toMeasure]
    fun ω ↦ annulusError M j z ω.val := by
  let s : {s : ℝ // 0 < s} := ⟨1 / 32, by norm_num⟩
  have hatom (n : ℤ) (y : Fin d → ℤ) := boundedCellError_ae_cutoffObservable M (z + latticePt n y) n
  filter_upwards [ae_all_iff.2 (fun n : ℤ ↦ ae_all_iff.2 (hatom n))] with ω hω
  change annularKickE M s j (Cutoff.translateCutoffSample z ω) = _
  unfold annularKickE annulusError
  rw [← (innerScaleEquiv j).tsum_eq]
  refine tsum_congr fun i ↦ ?_
  let n : ℤ := j - 1 - i
  have hdiff : (j - n).toNat = i + 1 := by dsimp [n]; omega
  change ENNReal.ofReal (weightThird ((s : ℝ) / 2) (j - n).toNat *
    kickAnnMax M s j n (Cutoff.translateCutoffSample z ω)) = _
  rw [hdiff, ENNReal.ofReal_mul (weightThird_pos _).le,
    ← iSup_ofReal_annularErrorObservable_eq M s (show n ≤ j by dsimp [n]; omega),
    iSup_subtype]
  have hw : weightThird ((s : ℝ) / 2) (i + 1) =
      (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((i : ℝ) + 1)) := by
    rw [weightThird_eq]
    norm_num [s, neg_mul]
  simp only [hw, latticeAnnulusSet, Set.mem_ofPred_eq, ← cube_zero_eq]
  congr 1
  refine iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
  have hpt : triadicLatticePoint n y = latticePt n y := rfl
  rw [hpt, LagrangianIntermittency.ABK5.liabkloc_translateCutoffSample_add,
    add_comm (latticePt n y) z]
  exact congrArg ENNReal.ofReal (hω n y).symm

/-- ABK26's halved annulus series at a translated sample is the series of
annulus observables at that centre. -/
theorem annularHalfSum_ae_eq_annulusError_series (M : ABKModel d) (z : Vec d) (j : ℤ) :
    (fun ω : Cutoff.CutoffSample d ↦
      annularHalfSum M ⟨1 / 32, by norm_num⟩ j (Cutoff.translateCutoffSample z ω)) =ᵐ[
        (Cutoff.cutoffSampleLaw M).toMeasure]
    fun ω ↦ ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 64 : ℝ) * i)) *
      annulusError M (j - i) z ω.val := by
  filter_upwards [ae_all_iff.2 (fun i : ℕ ↦ annularKickE_ae_eq_annulusError M z (j - i))] with ω hω
  rw [annularHalfSum_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [hω i, weightThird_eq]
  norm_num [neg_mul]

end QuenchedIntermittency
