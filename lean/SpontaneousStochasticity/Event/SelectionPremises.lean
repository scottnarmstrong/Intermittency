module

public import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.SelectionGrid.CubeLimits
import SpontaneousStochasticity.Tight.CompactModulus

/-! # Killed convergence and tightness on the final selection event -/

public section

namespace SpontaneousStochasticity.Event

open Homogenization Set
open Interfaces.Event Interfaces.Gridselect Interfaces.Tight

/-- The final event retains the two pointwise selection premises for both signs. -/
theorem selectionIStmt_cond : selectionIStmt := by
  intro d hd gamma hg P cc hcc c hc _ A hA k _ a occ hocc S D star hreg j neg
  let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  have hj : j.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) :=
    hocc (event_omegaStar_subset_occ gamma a occ S D j.2)
  have ht := Tight.tightness_on_omega_tight hd hg P cc hcc c hc A hA
    sample (event_symmetryHull_subset gamma _ hj).1.2 neg
  refine ⟨?_, ht⟩
  let signed := if neg then Gauge.negateOmegaReg sample else sample
  have hsigned : signed.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) := by
    cases neg
    · exact hj
    · exact (event_symmetryHull_sign gamma _ j.1).mpr hj
  exact SelectionGrid.gridKilledResolventsConverge hd hg hcc signed
    (event_symmetryHull_subset gamma _ hsigned).1.1

end SpontaneousStochasticity.Event
