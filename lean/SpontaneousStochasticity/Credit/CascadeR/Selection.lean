module

public import SpontaneousStochasticity.Interfaces.Autocorr
public import SpontaneousStochasticity.Interfaces.Chain
public import SpontaneousStochasticity.Interfaces.Closed
public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Interfaces.Gridselect
public import SpontaneousStochasticity.Interfaces.Reinsert
public import SpontaneousStochasticity.Interfaces.Selectroot
public import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Autocorr.Annealed
import SpontaneousStochasticity.Chain.Tails
import SpontaneousStochasticity.Closed.ExitTransform
import SpontaneousStochasticity.Credit.CascadeR.Rate
import SpontaneousStochasticity.Credit.Discharge.OperatorInterfaces1
import SpontaneousStochasticity.Credit.Discharge.PathInterfaces1
import SpontaneousStochasticity.Credit.Discharge.PathInterfacesSupplement2
import SpontaneousStochasticity.Credit.Pass3.Exports
import SpontaneousStochasticity.Credit.Tight
import SpontaneousStochasticity.Event.Selection
import SpontaneousStochasticity.Markov.Assembly
import SpontaneousStochasticity.SelectionGrid.SelectionEvent
import SpontaneousStochasticity.SelectionTheorem.Deduction
import SpontaneousStochasticity.Tight.TightnessRoots

/-! # Closed-cube events, tightness, and path selection from joint reinsertion -/

public section

namespace SpontaneousStochasticity.CascadeR

theorem closedCubeEventExistsStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Closed.closedCubeEventExistsStmt := by
  intro d cstar hd hcstar
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨kappa, hkappa⟩ := (rateIIStmt_givenR_cond hR) d cstar hd hcstar
  obtain ⟨gamma0, hpos, hcap, hclosed⟩ :=
    Closed.closedCubeStmt_holds d cstar hd hcstar kappa hkappa
  exact ⟨gamma0, hpos, hcap, fun gamma hgamma hsmall =>
    (hclosed gamma hgamma hsmall).1⟩

theorem selectionPropStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Event.selectionPropStmt :=
  Event.selectionPropStmt_cond (rateIIStmt_givenR_cond hR) Closed.closedCubeStmt_holds
    Markov.selectionCompactUniformStmt_holds Markov.selectionFellerStmt_holds
    Markov.selectionDualityStmt_holds

theorem tightnessIStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Tight.tightnessIStmt :=
  Tight.tightnessIStmt_cond (rateIIStmt_givenR_cond hR) Closed.closedCubeStmt_holds
    Closed.closedCubeExitTransformStmt_cond

theorem tightnessIiStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Tight.tightnessIiStmt :=
  Tight.tightnessIiStmt_cond (rateIIStmt_givenR_cond hR) Closed.closedCubeStmt_holds
    Closed.closedCubeExitTransformStmt_cond

theorem selectionSelectionEventStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Gridselect.selectionSelectionEventStmt :=
  SelectionGrid.selectionSelectionEventStmt_cond Tight.omegaTightStmt_holds
    (tightnessIiStmt_givenR_cond hR)

theorem selectionStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Selectroot.selectionStmt :=
  Interfaces.Selectroot.selectionStmt_cond (closedCubeEventExistsStmt_givenR_cond hR)
    Markov.selectionCompactUniformStmt_holds Event.selectionIiStmt_holds
    PathModulus.occupationModulusIvStmt_holds

theorem autocorrelationStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Autocorr.autocorrelationStmt :=
  Autocorr.autocorrelationStmt_cond Invariance.dissInvarianceIiStmt_holds
    Event.limitCovarianceCStmt_holds Event.limitEventStmt_holds (selectionStmt_givenR_cond hR)

theorem tailsIvStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Chain.tailsIvStmt :=
  Chain.tailsIvStmt_cond (selectionStmt_givenR_cond hR)

end SpontaneousStochasticity.CascadeR
