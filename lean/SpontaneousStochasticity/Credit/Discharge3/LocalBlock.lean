module

public import SpontaneousStochasticity.Interfaces.Localblock
import SpontaneousStochasticity.LocalBlock.Contraction

/-! # Unconditional local-block estimate -/

public section

namespace SpontaneousStochasticity.LocalBlock

/-- Unconditional form of the estimate used in `p.local.block`. -/
theorem localBlockStmt_holds : Interfaces.Localblock.localBlockStmt :=
  localBlockStmt_cond

end SpontaneousStochasticity.LocalBlock
