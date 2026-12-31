module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Tight.CompactModulus
import SpontaneousStochasticity.Tight.FullEventTightness
import SpontaneousStochasticity.Tight.SmallViscosity

/-! # Exit times and tightness under the standing shell law

The rate exponent supplies the common closed-cube event. Restricting the
admissible range of the scaling exponent lets the threshold construction
and this event apply to the same shell law.
-/

public section

namespace SpontaneousStochasticity.Tight

open Interfaces Interfaces.Tight

/-- The probability-one event uses the exponent from `p.rate`(ii) and the event clause of
`p.closed.cube`. -/
private theorem tight_closed_cube_event_exists_cond
    (h_rateII : Bilinear.rateIIStmt) (h_closed : Closed.closedCubeStmt) :
    Closed.closedCubeEventExistsStmt := by
  intro d cstar hd hcstar
  let : NeZero d := ⟨by omega⟩
  obtain ⟨kappa, hkappa⟩ := h_rateII d cstar hd hcstar
  obtain ⟨g₀, hg₀, hcap, hcc⟩ := h_closed d cstar hd hcstar kappa hkappa
  exact ⟨g₀, hg₀, hcap, fun gamma hpos hsmall => (hcc gamma hpos hsmall).1⟩

/-- Proposition 2.6(i), with one constant for the event probability, the
early exit estimate and the limiting transform. The hypotheses are the statements `p.rate`(ii),
`p.closed.cube` and `p.closed.cube` (exit transform). -/
theorem tightnessIStmt_cond
    (h_rateII : Bilinear.rateIIStmt) (h_closed : Closed.closedCubeStmt)
    (h_exit : Closed.closedCubeExitTransformStmt) :
    tightnessIStmt := by
  intro d hd cstar hcstar
  obtain ⟨gCC, hgCC, _, hcc⟩ := tight_closed_cube_event_exists_cond h_rateII h_closed d cstar hd hcstar
  obtain ⟨gExit, hExit⟩ := tight_small_viscosity_of_closed_cube_event_cond h_exit d hd cstar hcstar
  refine ⟨⟨min gCC gExit.1, lt_min hgCC gExit.2.1, (min_le_right _ _).trans gExit.2.2⟩, ?_⟩
  intro gamma hg
  have hγCC : gamma ≤ gCC := hg.2.trans (min_le_left _ _)
  have hγExit : gamma ≤ gExit.1 := hg.2.trans (min_le_right _ _)
  obtain ⟨c, hc, hA⟩ := hExit gamma ⟨hg.1, hγExit⟩
  refine ⟨c, hc, ?_⟩
  intro P hP
  obtain ⟨cc, hccP⟩ := hcc gamma hg.1 hγCC P hP
  obtain ⟨A, _, hcube⟩ := hA P hP cc hccP
  exact fun m n hmn z hz => ⟨A m n z, hcube m n hmn z hz⟩

/-- Proposition 2.6(ii), pointwise on the named event and almost surely under
the standing shell law. The hypotheses are the statements `p.rate`(ii), `p.closed.cube` and
`p.closed.cube` (exit transform). -/
theorem tightnessIiStmt_cond
    (h_rateII : Bilinear.rateIIStmt) (h_closed : Closed.closedCubeStmt)
    (h_exit : Closed.closedCubeExitTransformStmt) :
    tightnessIiStmt := by
  refine ⟨tightness_on_omega_tight, ?_⟩
  intro d hd cstar hcstar
  obtain ⟨gCC, hgCC, _, hcc⟩ := tight_closed_cube_event_exists_cond h_rateII h_closed d cstar hd hcstar
  obtain ⟨gTight, hTight⟩ := tightness_ae_of_closed_cube_event_cond h_exit d hd cstar hcstar
  refine ⟨⟨min gCC gTight.1, lt_min hgCC gTight.2.1, (min_le_right _ _).trans gTight.2.2⟩, ?_⟩
  intro gamma hg P hP
  have hγCC : gamma ≤ gCC := hg.2.trans (min_le_left _ _)
  have hγTight : gamma ≤ gTight.1 := hg.2.trans (min_le_right _ _)
  obtain ⟨cc, hccP⟩ := hcc gamma hg.1 hγCC P hP
  exact hTight gamma ⟨hg.1, hγTight⟩ P hP cc hccP

end SpontaneousStochasticity.Tight
