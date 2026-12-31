module

public import SpontaneousStochasticity.Interfaces.Lpselect
import SpontaneousStochasticity.LimitSelection.Selection
import SpontaneousStochasticity.LimitSelection.Identification
import SpontaneousStochasticity.LimitSelection.Measurability
import SpontaneousStochasticity.Closed.EventSupport

/-! # Identification and measurability on the supplied selection carrier -/

public section

namespace SpontaneousStochasticity.LimitSelection

open Filter Homogenization MeasureTheory Pathtest Resolvent Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Tight
open scoped Topology

/-- Identification from the supplied fixed-start convergence. -/
theorem selectionIdentificationStmt_holds : selectionIdentificationStmt := by
  intro d hd gamma hg j h ht L hL k lam f hf x
  let F := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
  let : F.NeBot := Closed.closedCube_positiveViscosity_neBot
  have hnu : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) F (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  exact selection_identification_of_tendsto hd hg j h ht hnu tendsto_const_nhds
    (hL x) k lam f hf

/-- Lemma 8.1 at a sample satisfying the selection premises. -/
theorem selectionLemmaStmt_holds : selectionLemmaStmt := by
  intro d hd gamma hg j h ht
  let L := selectedPathLaw hd hg j h ht
  have hfixed : isSelectedPathLaw hd hg j L := fun x =>
    (selectedPathLaw_joint_tendsto hd hg j h ht x).comp (tendsto_id.prodMk tendsto_const_nhds)
  refine ⟨L, hfixed, ?_, selectionIdentificationStmt_holds hd hg j h ht L hfixed⟩
  intro x start nu hx _ hnu
  exact (selectedPathLaw_joint_tendsto hd hg j h ht x).comp
    ((tendsto_selection_viscosity hnu).prodMk hx)

/-- The first clause of the selection proposition at a supplied sample. -/
theorem selectionConditionalStmt_holds : selectionConditionalStmt := by
  intro d hd gamma hg j h ht
  obtain ⟨L, hf, hm, _⟩ := selectionLemmaStmt_holds hd hg j h ht
  exact ⟨L, hf, hm⟩

/-- Joint measurability for the supplied selected path laws. -/
theorem selectionMeasurabilityStmt_holds : Interfaces.Lpselect.selectionMeasurabilityStmt := by
  intro d hd gamma hg P cc _ c _ _ A _ k _ sel hreg neg L hL
  exact measurable_selectedPathLaw hd hg hreg neg L hL

end SpontaneousStochasticity.LimitSelection
