module

public import AnomalousScaling.Weighted.BaseEvent.Condition
public import AnomalousScaling.Weighted.Base.CutoffError
public import Algsuperdiff.Section3.Cutoff.ShellIndependence

/-!
# Dependence on the lower shell prefix

AZ 08:365. The local good event is almost surely determined by the lower
prefix, and the literal corrected cutoff error depends on that prefix
pointwise on the space of admissible samples.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root Cutoff

variable {d : ℕ}

private theorem base_completion_representative {Ω : Type*} [borelΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {m : MeasurableSpace Ω} {A : Set Ω}
    (hA : MeasurableSet[@completion Ω borelΩ μ m] A) :
    ∃ B, MeasurableSet[m] B ∧ A =ᵐ[μ] B := by
  classical
  unfold completion at hA
  rw [← @MeasurableSpace.generateFrom_measurableSet Ω m,
    MeasurableSpace.generateFrom_sup_generateFrom] at hA
  induction hA with
  | basic s hs =>
    rcases (Set.mem_union _ _ _).1 hs with hs | hs
    · exact ⟨s, hs, Filter.EventuallyEq.rfl⟩
    · exact ⟨∅, MeasurableSet.empty, (ae_eq_empty.2 hs)⟩
  | empty => exact ⟨∅, MeasurableSet.empty, Filter.EventuallyEq.rfl⟩
  | compl s _ hs =>
    obtain ⟨B, hm, he⟩ := hs
    exact ⟨Bᶜ, hm.compl, ae_eq_set_compl_compl.2 he⟩
  | iUnion f _ hf =>
    choose B hm he using hf
    refine ⟨⋃ n, B n, MeasurableSet.iUnion hm, ?_⟩
    filter_upwards [ae_all_iff.2 he] with ω hω
    exact propext (by simp only [Set.mem_iUnion]; exact exists_congr (fun n ↦ iff_of_eq (hω n)))

private theorem base_inside_le_prefix (M : ABKModel d) (w : Window d) :
    insideSigma M w ≤ completion M.P.toMeasure (shellIndexSigma (Set.Iic w.scale)) := by
  refine sup_le_sup_right (iSup₂_le fun k hk ↦ iSup₂_le fun x _ ↦ ?_) _
  exact ((ShellField.measurable_eval x).comp
    (measurable_shellCoordinate_shellIndexSigma (show k ∈ Set.Iic w.scale from hk))).comap_le

/-- On one common full-measure set the local good event is read from the
coordinates at scales at most the window scale. -/
theorem exists_baseLocalGood_prefix (M : ABKModel d) (hrot : IsRotationInvariant M)
    (w : Window d) (δ : ℝ) {i : ℤ} (hi : i ≤ w.scale) {z : Vec d}
    (hz : z ∈ openCubeSet (originCube d w.scale)) :
    ∃ A : Set (ShellSeq d), MeasurableSet[shellIndexSigma (Set.Iic w.scale)] A ∧
      ∀ᵐ ω ∂M.P.toMeasure, (windowSample M w ω ∈ baseLocalGood M w.scale δ i z ↔ ω ∈ A) := by
  have h := measurableSet_baseLocalGood_insideSigma M hrot w δ hi hz
  have h' : MeasurableSet[insideSigma M w]
      {ω | windowSample M w ω ∈ baseLocalGood M w.scale δ i z} := by
    refine measurableSet_sigmaLE_of_ae_eq M h ?_
    filter_upwards [windowSample_ae M w] with ω hω
    have hg : LowerTailGood (envPull (w.rot : Mat d) w.centre ω) :=
      hω ▸ (windowSample M w ω).2
    have he : windowSample M w ω = ⟨_, hg⟩ := Subtype.ext hω
    refine propext ?_
    change windowSample M w ω ∈ baseLocalGood M w.scale δ i z ↔
      ∃ h' : LowerTailGood (envPull (w.rot : Mat d) w.centre ω),
        (⟨_, h'⟩ : CutoffSample d) ∈ baseLocalGood M w.scale δ i z
    rw [he]
    exact ⟨fun hm ↦ ⟨hg, hm⟩, fun ⟨_, hm⟩ ↦ hm⟩
  obtain ⟨A, hA, he⟩ := base_completion_representative (base_inside_le_prefix M w _ h')
  exact ⟨A, hA, he.mono fun _ hω ↦ iff_of_eq hω⟩

theorem base_cutoff_eq_of_prefix {η ξ : CutoffSample d} {top m : ℤ}
    (hm : m ≤ top) (h : ∀ k ≤ top, ξ.1 k = η.1 k) : cutoff m ξ = cutoff m η := by
  ext x i j
  rw [cutoff_apply_entry, cutoff_apply_entry]
  exact tsum_congr fun r ↦ by
    rw [h (m - r) (sub_le_self m (Int.natCast_nonneg r) |>.trans hm)]

/-- Agreement of the literal centered cutoff errors follows from agreement
of the stream cutoffs through the top. -/
theorem homogErrorS_cutoff_sub_average_congr_prefix [NeZero d] (M : ABKModel d)
    {i L top : ℤ} (hi : i ≤ L) (hL : L ≤ top) (z : Vec d) {η ξ : CutoffSample d}
    (h : ∀ k ≤ top, ξ.1 k = η.1 k) :
    homogErrorS (1 / 32) 1 z i (fun x ↦ coeffField M.nu L ξ.1 x -
      volumeAverageMat (cube z i) (fun y ↦ cutoffSum L ξ.1 y - cutoffSum i ξ.1 y)) (sigmaBar M i) =
    homogErrorS (1 / 32) 1 z i (fun x ↦ coeffField M.nu L η.1 x -
      volumeAverageMat (cube z i) (fun y ↦ cutoffSum L η.1 y - cutoffSum i η.1 y)) (sigmaBar M i) := by
  have hcut (m : ℤ) (hm : m ≤ top) : cutoffSum m ξ.1 = cutoffSum m η.1 := by
    rw [cutoffSum, cutoffSum, dite_eq_left ξ.property, dite_eq_left η.property,
      base_cutoff_eq_of_prefix hm h]
  have hcoeff : coeffField M.nu L ξ.1 = coeffField M.nu L η.1 := by
    rw [coeffField, coeffField, dite_eq_left ξ.property, dite_eq_left η.property,
      coefficientCutoff, coefficientCutoff, base_cutoff_eq_of_prefix hL h]
  simp only [hcoeff, hcut L hL, hcut i (hi.trans hL)]

end AnomalousScaling.Weighted
