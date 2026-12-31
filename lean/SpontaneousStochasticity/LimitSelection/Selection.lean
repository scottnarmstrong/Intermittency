module

public import SpontaneousStochasticity.Interfaces.Lpselect
import SpontaneousStochasticity.LimitSelection.Identification
import SpontaneousStochasticity.LimitSelection.Compactness
import SpontaneousStochasticity.LimitSelection.Measurability
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Pathtest.Separation
import SpontaneousStochasticity.Pathtest.Family
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences
import Mathlib.Topology.Ultrafilter

/-! # Selection and uniqueness at one regular sample -/

public section

namespace SpontaneousStochasticity.LimitSelection

open Filter Homogenization MeasureTheory Pathtest Resolvent Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Tight
open scoped BoundedContinuousFunction Topology ZeroAtInfty

variable {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
  (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
  (h : killedResolventsConverge hd hg j) (ht : viscousTightFromCompacts hd hg j)

include ht in
/-- Tightness from compact sets gives a weakly convergent subsequence of every
subsequence with converging starts and viscosities tending to zero. -/
theorem exists_viscousPathLaw_subsequence {nu : ℕ → Ioi (0 : ℝ)} {start : ℕ → Vec d}
    {x : Vec d} (hnu : Tendsto (fun n => (nu n : ℝ)) atTop (𝓝 0))
    (hx : Tendsto start atTop (𝓝 x)) (subseq : ℕ → ℕ) (hsubseq : StrictMono subseq) :
    ∃ (P : PathLaw d) (further : ℕ → ℕ), StrictMono further ∧
      Tendsto (fun n => Viscous.livePathLawFor hd hg j (nu (subseq (further n)))
        (start (subseq (further n)))) atTop (𝓝 P) := by
  let K := insert x (range start)
  have hc := isCompact_closure_viscousPathLaws hd hg j ht hx.isCompact_insert_range
  have he : ∀ᶠ n in atTop, Viscous.livePathLawFor hd hg j (nu n) (start n) ∈
      closure {Q : PathLaw d | ∃ (v : Ioi (0 : ℝ)), (v : ℝ) ≤ 1 ∧
        ∃ y ∈ K, Q = Viscous.livePathLawFor hd hg j v y} := by
    filter_upwards [hnu.eventually_lt tendsto_const_nhds (by norm_num : (0 : ℝ) < 1)]
      with n hnν
    exact subset_closure ⟨nu n, hnν.le, start n, mem_insert_of_mem _ (mem_range_self n), rfl⟩
  obtain ⟨P, _, further, hmono, hlim⟩ :=
    hc.tendsto_subseq' (hsubseq.tendsto_atTop.eventually he).frequently
  exact ⟨P, further, hmono, hlim⟩

include h ht in
private theorem selection_limit_of_limits_eq
    {ι κ : Type*} {l : Filter ι} {l' : Filter κ} [l.NeBot] [l'.NeBot]
    {nu : ι → Ioi (0 : ℝ)} {mu : κ → Ioi (0 : ℝ)} {start : ι → Vec d} {start' : κ → Vec d}
    {x : Vec d} {P P' : PathLaw d}
    (hnu : Tendsto (fun n => (nu n : ℝ)) l (𝓝 0)) (hx : Tendsto start l (𝓝 x))
    (hP : Tendsto (fun n => Viscous.livePathLawFor hd hg j (nu n) (start n)) l (𝓝 P))
    (hmu : Tendsto (fun n => (mu n : ℝ)) l' (𝓝 0)) (hx' : Tendsto start' l' (𝓝 x))
    (hP' : Tendsto (fun n => Viscous.livePathLawFor hd hg j (mu n) (start' n)) l' (𝓝 P')) :
    P = P' := by
  obtain ⟨D, _, hD, hc⟩ := exists_countable_dense_pathTestData d
  apply pathLaw_eq_of_pathTests D hD P P'
  intro k n g
  let lam (i : Fin k.val) : Ioi (0 : ℝ) :=
    ⟨((n i : ℕ) : ℝ), Nat.cast_pos.mpr (n i).pos⟩
  let f (i : Fin k.val) : Vec d →ᵇ ℝ := (g i).1.toBCF
  have hf (i : Fin k.val) : HasCompactSupport (f i) := hc _ (g i).2
  obtain ⟨u, hu, huT⟩ := selection_identification_of_tendsto hd hg j h ht hnu hx hP k lam f hf
  obtain ⟨v, hv, hvT⟩ := selection_identification_of_tendsto hd hg j h ht hmu hx' hP' k lam f hf
  let eligible : Set ℕ+ :=
    {M | x ∈ triadicCube d M ∧ (∀ i, tsupport (f i : Vec d → ℝ) ⊆ triadicCube d M)}
  have hlarge : ∀ᶠ M : ℕ+ in atTop, M ∈ eligible := by
    have hs (i : Fin k.val) : ∀ᶠ M : ℕ+ in atTop, tsupport (f i : Vec d → ℝ) ⊆ triadicCube d M :=
      eventually_subset_selectionCube (hf i)
    filter_upwards [eventually_subset_selectionCube (isCompact_singleton (x := x)),
      eventually_all.mpr hs] with M hxM hsup
    exact ⟨hxM (mem_singleton x), hsup⟩
  let : (comap (Subtype.val : eligible → ℕ+) atTop).NeBot :=
    comap_neBot fun s hs =>
      let ⟨M, hM, hel⟩ := ((show ∀ᶠ M in atTop, M ∈ s from hs).and hlarge).exists
      ⟨⟨M, hel⟩, hM⟩
  have he (M : eligible) : u M = v M := by
    obtain ⟨a, ha, hlim⟩ := hu M
    obtain ⟨b, hb, hlim'⟩ := hv M
    have hab : a = b := funext fun i => Subtype.ext (Lp.ext ((ha i).trans (hb i).symm))
    subst b
    let : (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
      Closed.closedCube_positiveViscosity_neBot
    exact tendsto_nhds_unique hlim.1 hlim'.1
  exact tendsto_nhds_unique huT (hvT.congr fun M => congrArg (fun w => w ⟨x, subset_closure M.2.1⟩)
    (he M).symm)

include h ht in
/-- There is a unique joint limit as viscosity tends to zero and the start
approaches the given position. The compactness and test arguments apply to
every cluster point in the compact closure provided by Prokhorov's theorem. -/
theorem existsUnique_selection_joint_limit (x : Vec d) :
    ∃! P : PathLaw d,
      Tendsto (fun p : Ioi (0 : ℝ) × Vec d => Viscous.livePathLawFor hd hg j p.1 p.2)
        (comap Subtype.val (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 x) (𝓝 P) := by
  let F := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
  let : F.NeBot := Closed.closedCube_positiveViscosity_neBot
  let G := F ×ˢ 𝓝 x
  let L (p : Ioi (0 : ℝ) × Vec d) := Viscous.livePathLawFor hd hg j p.1 p.2
  have hnu : Tendsto (fun p : Ioi (0 : ℝ) × Vec d => (p.1 : ℝ)) G (𝓝 0) :=
    (tendsto_comap.mono_right nhdsWithin_le_nhds).comp tendsto_fst
  have hx : Tendsto (Prod.snd : Ioi (0 : ℝ) × Vec d → Vec d) G (𝓝 x) := tendsto_snd
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  have hc := isCompact_closure_viscousPathLaws hd hg j ht hK
  have he : ∀ᶠ p in G, L p ∈ closure {Q : PathLaw d | ∃ (nu : Ioi (0 : ℝ)), (nu : ℝ) ≤ 1 ∧
      ∃ y ∈ K, Q = Viscous.livePathLawFor hd hg j nu y} := by
    filter_upwards [hx hKx, hnu.eventually_lt tendsto_const_nhds (by norm_num : (0 : ℝ) < 1)]
      with p hp hpν
    exact subset_closure ⟨p.1, hpν.le, p.2, hp, rfl⟩
  obtain ⟨P, _, hP⟩ := hc.exists_mapClusterPt_of_frequently he.frequently
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hP
  have hlimAll : Tendsto L G (𝓝 P) := by
    apply hc.tendsto_nhds_of_unique_mapClusterPt he
    intro P' _ hP'
    obtain ⟨U', hU', hlim'⟩ := mapClusterPt_iff_ultrafilter.mp hP'
    exact selection_limit_of_limits_eq hd hg j h ht (hnu.mono_left hU') (hx.mono_left hU') hlim'
      (hnu.mono_left hU) (hx.mono_left hU) hlim
  exact ⟨P, hlimAll, fun P' hP' => tendsto_nhds_unique hP' hlimAll⟩

/-- The selected law is defined on precisely the premises of the fixed-stream
selection lemma by uniqueness of the joint weak limit. -/
noncomputable def selectedPathLaw (x : Vec d) : PathLaw d :=
  Classical.choose (existsUnique_selection_joint_limit hd hg j h ht x)

/-- Characterization of the selected law by its joint viscosity/start limit. -/
theorem selectedPathLaw_joint_tendsto (x : Vec d) :
    Tendsto (fun p : Ioi (0 : ℝ) × Vec d => Viscous.livePathLawFor hd hg j p.1 p.2)
      (comap Subtype.val (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 x) (𝓝 (selectedPathLaw hd hg j h ht x)) := by
  unfold selectedPathLaw
  exact (Classical.choose_spec (existsUnique_selection_joint_limit hd hg j h ht x)).1

/-- Test identification for any family satisfying the fixed-start convergence.
The hypothesis `p.selection` (selection event) supplies the deterministic premises on the common
event. -/
theorem selectionIdentificationStmt_cond (h_selection : selectionSelectionEventStmt) :
    selectionIdentificationStmt := by
  have _ : selectionSelectionEventStmt := @h_selection
  intro d hd gamma hg j h ht L hL k lam f hf x
  let F := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
  let : F.NeBot := Closed.closedCube_positiveViscosity_neBot
  have hnu : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) F (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  exact selection_identification_of_tendsto hd hg j h ht hnu tendsto_const_nhds
    (hL x) k lam f hf

/-- Lemma 8.1. Input `p.selection` (selection event) supplies the deterministic premises on the
common event. -/
theorem selectionLemmaStmt_cond (h_selection : selectionSelectionEventStmt) :
    selectionLemmaStmt := by
  intro d hd gamma hg j h ht
  let L := selectedPathLaw hd hg j h ht
  have hfixed : isSelectedPathLaw hd hg j L := fun x =>
    (selectedPathLaw_joint_tendsto hd hg j h ht x).comp (tendsto_id.prodMk tendsto_const_nhds)
  refine ⟨L, hfixed, ?_, selectionIdentificationStmt_cond h_selection hd hg j h ht L hfixed⟩
  intro x start nu hx _ hnu
  exact (selectedPathLaw_joint_tendsto hd hg j h ht x).comp
    ((tendsto_selection_viscosity hnu).prodMk hx)

/-- The first clause of the selection proposition.
Hypothesis: the statement of `p.selection` (selection event). -/
theorem selectionConditionalStmt_cond (h_selection : selectionSelectionEventStmt) :
    selectionConditionalStmt := by
  intro d hd gamma hg j h ht
  obtain ⟨L, hf, hm, _⟩ := selectionLemmaStmt_cond h_selection hd hg j h ht
  exact ⟨L, hf, hm⟩

/-- The selected fixed-start family is unique. -/
theorem selectedPathLawExistsUnique : selectedPathLawExistsUniqueStmt := by
  intro d hd gamma hg j h ht
  let L := selectedPathLaw hd hg j h ht
  have hfixed : isSelectedPathLaw hd hg j L := fun x =>
    (selectedPathLaw_joint_tendsto hd hg j h ht x).comp (tendsto_id.prodMk tendsto_const_nhds)
  refine ⟨L, hfixed, fun L' hL' => ?_⟩
  exact funext fun x => tendsto_nhds_unique' Closed.closedCube_positiveViscosity_neBot
    (hL' x) (hfixed x)

end SpontaneousStochasticity.LimitSelection
