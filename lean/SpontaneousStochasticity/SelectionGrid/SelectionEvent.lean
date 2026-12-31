module

public import SpontaneousStochasticity.Interfaces.Gridselect
import SpontaneousStochasticity.SelectionGrid.Scales
import SpontaneousStochasticity.SelectionGrid.GridEvent
import SpontaneousStochasticity.SelectionGrid.Hull
import SpontaneousStochasticity.SelectionGrid.CubeLimits

/-! # The common full event for path-law selection -/

public section

namespace SpontaneousStochasticity.SelectionGrid

open Algsuperdiff.Frozen.Assumptions Homogenization Interfaces.Gridselect Interfaces.Tight
open Filter MeasureTheory Set
open scoped ENNReal
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)

private theorem gridProb_inter {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α)
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hPA : P.toMeasure A = 1) (hPB : P.toMeasure B = 1) :
    P.toMeasure (A ∩ B) = 1 := by
  apply (mem_ae_iff_prob_eq_one (hA.inter hB)).mp
  exact inter_mem ((mem_ae_iff_prob_eq_one hA).mpr hPA) ((mem_ae_iff_prob_eq_one hB).mpr hPB)

/-- Inputs from `e.omega.tight` and `p.tightness`(ii). The hypotheses on the supplied exit family
are precisely the conclusions of `p.tightness`(i) for the chosen events. -/
theorem selectionSelectionEventStmt_cond
    (h_omegaTight : omegaTightStmt) (h_tightnessIi : tightnessIiStmt) :
    selectionSelectionEventStmt := by
  intro d hd gamma cstar hg P hP cc hcc c hc hc1 A hA k hk
  let : NeZero d := ⟨by omega⟩
  have hAprob (m n : ℤ) (hmn : (d : ℤ) + 3 ≤ m - n)
      (z : Vec d) (hz : z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2))) :
      MeasurableSet (A m n z) ∧
        1 - ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ (m - n))) ≤ P.toMeasure (A m n z) :=
    ⟨(hA m n hmn z hz).1, (hA m n hmn z hz).2.1⟩
  obtain ⟨htMeas, htFull⟩ := h_omegaTight P cc hcc.1 hcc.2.1 c hc A (by
    intro m n hmn z hz
    obtain ⟨hmeas, hprob⟩ := hAprob m n hmn z hz
    refine ⟨hmeas, ?_⟩
    rw [measure_compl hmeas (measure_ne_top _ _), measure_univ]
    exact tsub_le_iff_right.mpr (by rw [add_comm]; exact tsub_le_iff_right.mp hprob))
  obtain ⟨C, _, hkm⟩ := limitKmStmt_cond d hd c hc hc1
  obtain ⟨hxMeas, hxFull⟩ := selectionGridEventStmt_cond hd P k A (by
    intro m R z hz
    have hgap : (d : ℤ) + 3 ≤ m.1 - limitGridInnerScale m.1 (k m) := by
      have hh := (hk m).1.1
      unfold limitGridInnerScale
      omega
    exact ⟨(hAprob m.1 _ hgap z hz.1).1, (hkm P A hAprob m.1 m.2 (k m) (hk m)).2.2 z hz.1 |>.2⟩)
  have hcct := hcc.1.inter htMeas
  have hcctFull := gridProb_inter P hcc.1 htMeas hcc.2.1 htFull
  obtain ⟨hsMeas, hsFull, hsub, hsign, hdilate⟩ :=
    selectionSymmetryHullStmt_cond gamma cstar P hP _ (hcct.inter hxMeas)
      (gridProb_inter P hcct hxMeas hcctFull hxFull)
  let sel := omegaSel gamma cc (omegaTight cc A) (omegaEx k A)
  have hreg : sel ⊆ OmegaReg d gamma := fun _ hj => hcc.2.2.1 (hsub hj).1.1
  refine ⟨hsMeas, hsFull, hsub, hsign, hdilate, hreg, ?_⟩
  intro j neg
  let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  have hsample : sample.1 ∈ omegaTight cc A := (hsub j.2).1.2
  refine ⟨?_, h_tightnessIi.1 hd hg P cc hcc c hc A hA sample hsample neg⟩
  cases neg
  · exact gridKilledResolventsConverge hd hg hcc sample (hsub j.2).1.1
  · exact gridKilledResolventsConverge hd hg hcc (Gauge.negateOmegaReg sample)
      (hsub ((hsign j.1).mpr j.2)).1.1

end SpontaneousStochasticity.SelectionGrid
