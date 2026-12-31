module


public import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Tight.Event

/-! # Unconditional forms of the statements of the folder `Tight` -/

public section

namespace SpontaneousStochasticity.Tight

theorem omegaTightStmt_holds : Interfaces.Tight.omegaTightStmt :=
  @omegaTightStmt_cond

end SpontaneousStochasticity.Tight
