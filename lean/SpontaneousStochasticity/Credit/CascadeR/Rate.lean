module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Interfaces.Contract
public import SpontaneousStochasticity.Interfaces.Iterate
public import SpontaneousStochasticity.Interfaces.Reinsert
import SpontaneousStochasticity.Bilinear.Rate
import SpontaneousStochasticity.Credit.BlockReroute.BlockEnergy
import SpontaneousStochasticity.Credit.Discharge.BlockInterfaces2
import SpontaneousStochasticity.Credit.Discharge3.LocalBlock
import SpontaneousStochasticity.Credit.Discharge3.Omit
import SpontaneousStochasticity.Credit.TrimContract
import SpontaneousStochasticity.Fixed.CutoffEllipticity
import SpontaneousStochasticity.Iterate.Rate

/-! # Contraction, iteration, and resolvent rates from joint reinsertion -/

public section

namespace SpontaneousStochasticity.CascadeR

theorem contractionStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Contract.contractionStmt :=
  Contract.contractionStmt_cond2 Energy.blockEnergyStmt_holds_routed
    Omit.blockWidthsAdmissibleStmt_holds Omit.omissionStmt_holds hR
    Blocksetup.contractionGainStmt_holds LocalBlock.localBlockStmt_holds

theorem rateIterateStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Iterate.rateIterateStmt :=
  Iterate.rateIterateStmt_cond Fixed.fixedCutoffEllipticityStmt_holds
    (contractionStmt_givenR_cond hR)

theorem rateSensitivityStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Iterate.rateSensitivityStmt :=
  Iterate.rateSensitivityStmt_cond Fixed.fixedCutoffEllipticityStmt_holds
    (contractionStmt_givenR_cond hR)

theorem rateIStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Iterate.rateIStmt :=
  Iterate.rateIStmt_cond Fixed.fixedCutoffEllipticityStmt_holds (contractionStmt_givenR_cond hR)

theorem rateIIStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Bilinear.rateIIStmt :=
  Bilinear.rateIIStmt_cond (rateIterateStmt_givenR_cond hR)

theorem rateStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Bilinear.rateStmt :=
  Bilinear.rateStmt_cond (rateIterateStmt_givenR_cond hR) (rateIStmt_givenR_cond hR)

end SpontaneousStochasticity.CascadeR
