module

public import SpontaneousStochasticity.Interfaces.Reinsert
import SpontaneousStochasticity.Reinsert.Close.Interface
import SpontaneousStochasticity.Reinsert.Diff.Diffusivity
import SpontaneousStochasticity.Reinsert.Pair.Pairing

/-! # The joint reinsertion estimate -/

public section

namespace SpontaneousStochasticity.Reinsert

/-- The joint diffusivity and mean-pairing estimate for restoring the lower shells. -/
theorem reinsertionStmt_holds : Interfaces.Reinsert.reinsertionStmt :=
  reinsertionStmt_cond reinsertionDiffusivityStmt_holds reinsertionPairingStmt_holds

end SpontaneousStochasticity.Reinsert
