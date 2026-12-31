module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Interfaces.Contract
public import SpontaneousStochasticity.Interfaces.Iterate
import SpontaneousStochasticity.Credit.Cascade.Reinsertion
import SpontaneousStochasticity.Credit.CascadeR.Rate

/-! # Contraction, iteration, and resolvent rates -/

public section

namespace SpontaneousStochasticity.Cascade

theorem contractionStmt : Interfaces.Contract.contractionStmt :=
  CascadeR.contractionStmt_givenR_cond Reinsert.reinsertionStmt_holds

theorem rateIterateStmt : Interfaces.Iterate.rateIterateStmt :=
  CascadeR.rateIterateStmt_givenR_cond Reinsert.reinsertionStmt_holds

theorem rateSensitivityStmt : Interfaces.Iterate.rateSensitivityStmt :=
  CascadeR.rateSensitivityStmt_givenR_cond Reinsert.reinsertionStmt_holds

theorem rateIStmt : Interfaces.Iterate.rateIStmt :=
  CascadeR.rateIStmt_givenR_cond Reinsert.reinsertionStmt_holds

theorem rateIIStmt : Interfaces.Bilinear.rateIIStmt :=
  CascadeR.rateIIStmt_givenR_cond Reinsert.reinsertionStmt_holds

theorem rateStmt : Interfaces.Bilinear.rateStmt :=
  CascadeR.rateStmt_givenR_cond Reinsert.reinsertionStmt_holds

end SpontaneousStochasticity.Cascade
