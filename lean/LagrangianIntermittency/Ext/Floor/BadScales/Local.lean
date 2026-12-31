module

public import LagrangianIntermittency.Ext.Floor.BadScales.Shell
public import LagrangianIntermittency.Ext.Floor.BadScales.Crossings
import LagrangianIntermittency.Ext.Floor.BadScales.Counts

/-! # Locality of the truncated site tests

The events `B_l` of `sections/06-floor.tex:189` use the shell at the
specified relative scale and, at zero, the good-cube event. Restriction to
tested sites places the crossing event in the annular cutoff sigma-field. -/

public section

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section3.Provider.Percolation
open Algsuperdiff.Section5.Percolation
open AnomalousScaling

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The truncated site family at one cube. -/
@[expose] def floorBad_site (M : ABKModel d) (Cgood δ₀ b₀ γ : ℝ)
    (i : ℤ) (r : ℕ) (z : Vec d) (l : ℕ) : Set (Cutoff.CutoffSample d) :=
  if hl : l ≤ r then
    {ω | b₀ * δ₀ * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (-(l : ℝ) / 8) <
        floorCharge M i (i + l) (by omega) z ω.1} ∪
      (if l = 0 then (goodCubeEvent M Cgood i z δ₀)ᶜ else ∅)
  else ∅

/-- Absence of all the short-shell failures is the locally good test of (9.10). -/
theorem floorBad_notMem_badSet (M : ABKModel d) (Cgood δ₀ b₀ γ : ℝ)
    (i : ℤ) (r : ℕ) (z : Vec d) (ω : Cutoff.CutoffSample d) :
    ω ∉ (⋃ l, floorBad_site M Cgood δ₀ b₀ γ i r z l) ↔
      ω ∈ goodCubeEvent M Cgood i z δ₀ ∧
        ∀ l : ℕ, l ≤ r → floorCharge M i (i + l) (by omega) z ω.1 ≤
          b₀ * δ₀ * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (-(l : ℝ) / 8) := by
  constructor
  · intro h
    have hs l : ω ∉ floorBad_site M Cgood δ₀ b₀ γ i r z l :=
      fun hl ↦ h (Set.mem_iUnion.2 ⟨l, hl⟩)
    have hzero := hs 0
    simp only [floorBad_site, Nat.zero_le, dite_true, ite_true, Set.mem_union,
      Set.mem_ofPred_eq, Set.mem_compl_iff, not_or, not_not] at hzero
    refine ⟨hzero.2, fun l hl ↦ le_of_not_gt fun hgt ↦ hs l ?_⟩
    rw [floorBad_site, dite_eq_left hl]
    exact Or.inl hgt
  · rintro ⟨hG, hL⟩ h
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 h
    by_cases h : l ≤ r
    · rw [floorBad_site, dite_eq_left h] at hl
      rcases hl with hh | hh
      · exact not_lt_of_ge (hL l h) hh
      · split at hh
        · exact hh hG
        · exact hh
    · rw [floorBad_site, dite_eq_right h] at hl
      exact hl

/-- A truncated site event is Borel on the cutoff sample. -/
theorem floorBad_site_measurableSet (M : ABKModel d) (Cgood δ₀ b₀ γ : ℝ)
    (i : ℤ) (r : ℕ) (z : Vec d) (l : ℕ) :
    MeasurableSet (floorBad_site M Cgood δ₀ b₀ γ i r z l) := by
  by_cases hl : l ≤ r
  · let j : ℤ := i + l
    have hij : i ≤ j := by dsimp [j]; omega
    have hval : Measurable (Subtype.val : Cutoff.CutoffSample d → ℤ → ShellField d) :=
      measurable_subtype_coe
    have hcoord : Measurable (fun ω : Cutoff.CutoffSample d ↦ ω.1 j) :=
      (measurable_pi_apply j).comp hval
    have hm : Measurable (fun ω : Cutoff.CutoffSample d ↦ floorCharge M i j hij z ω.1) :=
      (floorCharge_measurable_shell M i j hij z).comp hcoord
    rw [floorBad_site, dite_eq_left hl]
    refine (measurableSet_lt measurable_const hm).union ?_
    split
    · exact (measurableSet_goodCubeEvent M Cgood i z δ₀).compl
    · exact MeasurableSet.empty
  · rw [floorBad_site, dite_eq_right hl]
    exact MeasurableSet.empty

/-- The selected shell charge reads only its own restriction to a region
containing the closed test cube. -/
theorem floorCharge_measurable_local (M : ABKModel d) (i j m : ℤ) (hij : i ≤ j) (hjm : j ≤ m)
    (z : Vec d) {U : Set (Vec d)} (hU : closedCubeAt z i ⊆ U) :
    Measurable[Cutoff.cutoffSampleLocalSigma M m U]
      (fun ω : Cutoff.CutoffSample d ↦ floorCharge M i j hij z ω.1) := by
  have hball : Metric.closedBall z ((1 / 2 : ℝ) * (3 : ℝ) ^ i) ⊆ U := by
    rwa [← closedCubeAt_eq_closedBall]
  have hcoord : @Measurable (Cutoff.CutoffSample d) (ShellField d)
      (shellCoordinateLocalSigma j U) (ShellField.lihLocalSigma U) (fun ω ↦ ω.1 j) :=
    Measurable.of_comap_le le_rfl
  have hfirst := measurable_localCubeDerivNorm_translate_lihLocalSigma i z hball
  have hsecond := measurable_localCubeSecondDerivNorm_translate_lihLocalSigma i z hball
  exact (Measurable.const_mul ((hsecond.comp hcoord).add ((hfirst.comp hcoord).const_mul _)) _).mono
    ((shellCoordinateLocalSigma_le_cutoffShellLocalSigma hjm U).trans
      (MeasurableSpace.comap_mono (Cutoff.lowerShellLocalSigma_le_completion M m U))) le_rfl

/-- A truncated site event is local through any cutoff that includes its shell. -/
theorem floorBad_site_measurableSet_local (M : ABKModel d) (Cgood δ₀ b₀ γ : ℝ)
    (i m : ℤ) (r : ℕ) (z : Vec d) (l : ℕ) (hm : l ≤ r → i + l ≤ m)
    {U : Set (Vec d)} (hU : closedCubeAt z i ⊆ U) :
    MeasurableSet[Cutoff.cutoffSampleLocalSigma M m U] (floorBad_site M Cgood δ₀ b₀ γ i r z l) := by
  let : MeasurableSpace (Cutoff.CutoffSample d) := Cutoff.cutoffSampleLocalSigma M m U
  rw [floorBad_site]
  split
  next hl =>
    refine (measurableSet_lt measurable_const
      (floorCharge_measurable_local M i (i + l) m (by omega) (hm hl) z hU)).union ?_
    split
    · exact (measurableSet_goodCubeEvent_local_of_subset M Cgood i m z δ₀ (by have := hm hl; omega) hU).compl
    · exact MeasurableSet.empty
  · exact MeasurableSet.empty

/-- A crossing-count event is measurable in any sample sigma-field in which
the good-site events on its tested sites are measurable. -/
theorem floorBad_crossing_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    (r : ℕ) (hr : 4 ≤ r) (G : Site d → Set Ω)
    (hG : ∀ Γ, IsFloorCrossing r hr Γ → ∀ v ∈ Γ.tail, MeasurableSet (G v)) :
    MeasurableSet {ω | ∃ Γ : List (Site d), IsFloorCrossing r hr Γ ∧ Γ.Nodup ∧
      ({v | v ∈ Γ.tail ∧ ω ∈ G v}.ncard : ℝ) < (3 : ℝ) ^ r / 2} := by
  let P := {Γ : List (Site d) // IsFloorCrossing r hr Γ ∧ Γ.Nodup}
  have heq : {ω | ∃ Γ : List (Site d), IsFloorCrossing r hr Γ ∧ Γ.Nodup ∧
      ({v | v ∈ Γ.tail ∧ ω ∈ G v}.ncard : ℝ) < (3 : ℝ) ^ r / 2} =
      ⋃ Γ : P, {ω | ({v | v ∈ Γ.1.tail ∧ ω ∈ G v}.ncard : ℝ) < (3 : ℝ) ^ r / 2} := by
    ext ω
    constructor
    · rintro ⟨Γ, hΓ, hsimple, hω⟩
      exact Set.mem_iUnion.2 ⟨⟨Γ, hΓ, hsimple⟩, hω⟩
    · intro h
      obtain ⟨Γ, hω⟩ := Set.mem_iUnion.1 h
      exact ⟨Γ.1, Γ.2.1, Γ.2.2, hω⟩
  rw [heq]
  exact MeasurableSet.iUnion fun Γ : P ↦
    measurableSet_lt (floorBad_measurable_ncard {v | v ∈ Γ.1.tail} G
      (hG Γ.1 Γ.2.1)) measurable_const

end

end LagrangianIntermittency
