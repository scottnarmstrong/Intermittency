module

public import SpontaneousStochasticity.Interfaces.Domain
public import SpontaneousStochasticity.Interfaces.Reinsert
import SpontaneousStochasticity.Credit.CascadeR.Rate
import SpontaneousStochasticity.Credit.CascadeR.Selection
import SpontaneousStochasticity.Domain.Close.FluxInterface
import SpontaneousStochasticity.Domain.Close.Proposition
import SpontaneousStochasticity.Domain.Close.SubcriticalInterface

/-! # Generator domain estimates and flux locality from joint reinsertion -/

public section

namespace SpontaneousStochasticity.CascadeR

theorem domainIStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Domain.domainIStmt :=
  Domain.domainIStmt_cond (rateIIStmt_givenR_cond hR) (selectionPropStmt_givenR_cond hR)

theorem domainIiStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Domain.domainIiStmt :=
  Domain.domainIiStmt_cond (rateIIStmt_givenR_cond hR) (selectionPropStmt_givenR_cond hR)

theorem domain_proposition_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Domain.domainIStmt ∧ Interfaces.Domain.domainIiStmt :=
  Domain.domain_proposition_cond (rateIIStmt_givenR_cond hR) (selectionPropStmt_givenR_cond hR)

theorem domainFluxLocalityStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Domain.domainFluxLocalityStmt :=
  Domain.domainFluxLocalityStmt_cond (rateIIStmt_givenR_cond hR)
    (selectionPropStmt_givenR_cond hR)

theorem localizedDomainFluxExistsUniqueStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    Interfaces.Domain.localizedDomainFluxExistsUniqueStmt :=
  Domain.localizedDomainFluxExistsUniqueStmt_cond (rateIIStmt_givenR_cond hR)
    (selectionPropStmt_givenR_cond hR)

end SpontaneousStochasticity.CascadeR
