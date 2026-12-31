module

public import Algsuperdiff.Section3.Cutoff.ShellIndependence
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Completing the upper shells

The Fubini step of AZ Lemma `l.wt.base` (08:365). A positive-probability event
of the upper shells can be imposed on almost every fixed lower prefix while
preserving any property that holds almost surely for the full sequence.
-/

public section

open MeasureTheory ProbabilityTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.Weighted

open Cutoff

variable {d : ℕ}

private theorem map_shellBlocks (M : ABKModel d) (top : ℤ) :
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℤ ↦ ShellField d) (· ≤ top)
    M.P.toMeasure.map e =
      (M.P.toMeasure.map (fun ω ↦ (e ω).1)).prod (M.P.toMeasure.map (fun ω ↦ (e ω).2)) := by
  intro e
  let lo := fun ω : ShellSeq d ↦ (e ω).1
  let hi := fun ω : ShellSeq d ↦ (e ω).2
  have hlo : Measurable lo := measurable_fst.comp e.measurable
  have hhi : Measurable hi := measurable_snd.comp e.measurable
  have hlo' : Measurable[shellIndexSigma (Set.Iic top)]
      (fun ω : ShellSeq d ↦ fun k : {k : ℤ // k ≤ top} ↦ ω k) := by
    let : MeasurableSpace (ShellSeq d) := shellIndexSigma (Set.Iic top)
    exact Measurable.of_eval fun k ↦ measurable_shellCoordinate_shellIndexSigma k.2
  have hhi' : Measurable[shellIndexSigma (Set.Ioi top)]
      (fun ω : ShellSeq d ↦ fun k : {k : ℤ // ¬ k ≤ top} ↦ ω k) := by
    let : MeasurableSpace (ShellSeq d) := shellIndexSigma (Set.Ioi top)
    exact Measurable.of_eval fun k ↦ measurable_shellCoordinate_shellIndexSigma (not_le.mp k.2)
  have hdis : Disjoint (Set.Iic top) (Set.Ioi top) :=
    Set.disjoint_left.2 fun _ hk hk' ↦ (not_le_of_gt (show top < _ from hk')) (show _ ≤ top from hk)
  have hind : IndepFun lo hi M.P.toMeasure :=
    indepFun_of_measurable_shellIndexSigma_of_disjoint M hdis hlo' hhi'
  change M.P.toMeasure.map (fun ω ↦ (lo ω, hi ω)) =
    (M.P.toMeasure.map lo).prod (M.P.toMeasure.map hi)
  exact hind.map_prod_eq_prod_map_map hlo.aemeasurable hhi.aemeasurable


/-- An almost sure property admits completions through every positive-probability
event on the independent upper shell block, for almost every lower prefix. -/
theorem ae_exists_shellCompletion (M : ABKModel d) (top : ℤ)
    {G E : Set (ShellSeq d)} (hG : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ G)
    (hE : MeasurableSet[shellIndexSigma (Set.Ioi top)] E)
    (hEpos : M.P.toMeasure E ≠ 0) :
    ∀ᵐ ω ∂M.P.toMeasure, ∃ ξ ∈ G ∩ E, ∀ k ≤ top, ξ k = ω k := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℤ ↦ ShellField d) (· ≤ top)
  let lo := fun ω : ShellSeq d ↦ (e ω).1
  let hi := fun ω : ShellSeq d ↦ (e ω).2
  have hlo : Measurable lo := measurable_fst.comp e.measurable
  have hhi : Measurable hi := measurable_snd.comp e.measurable
  have hmap : MeasurePreserving e M.P.toMeasure
      ((M.P.toMeasure.map lo).prod (M.P.toMeasure.map hi)) := ⟨e.measurable, map_shellBlocks M top⟩
  have hG' := hmap.symm.quasiMeasurePreserving.ae hG
  have hsections := Measure.ae_ae_of_ae_prod hG'
  have hfactor : shellIndexSigma (d := d) (Set.Ioi top) ≤
      MeasurableSpace.comap hi inferInstance := by
    refine iSup₂_le fun k hk ↦ ?_
    have ht : Measurable[MeasurableSpace.comap hi inferInstance] hi := Measurable.of_comap_le le_rfl
    exact ((measurable_pi_apply ⟨k, not_le_of_gt hk⟩).comp ht).comap_le
  obtain ⟨E', hmE', he⟩ := MeasurableSpace.measurableSet_comap.mp (hfactor E hE)
  have hE' : (M.P.toMeasure.map hi) E' ≠ 0 := by
    rwa [Measure.map_apply hhi hmE', he]
  have hchoice : ∀ᵐ low ∂M.P.toMeasure.map lo, ∃ high ∈ E', e.symm (low, high) ∈ G := by
    filter_upwards [hsections] with low hlow
    exact ((frequently_ae_mem_iff.mpr hE').and_eventually hlow).exists
  filter_upwards [ae_of_ae_map hlo.aemeasurable hchoice] with ω hω
  obtain ⟨high, hhigh, hgood⟩ := hω
  refine ⟨e.symm (lo ω, high), ⟨hgood, ?_⟩, ?_⟩
  · rw [← he]
    change (e (e.symm (lo ω, high))).2 ∈ E'
    rwa [e.apply_symm_apply]
  · intro k hk
    change (if h : k ≤ top then lo ω ⟨k, h⟩ else high ⟨k, h⟩) = ω k
    rw [dite_eq_left hk]
    rfl

end AnomalousScaling.Weighted
