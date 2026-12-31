module


public import SpontaneousStochasticity.Interfaces.Closed
import SpontaneousStochasticity.Closed.ExitTransform
import SpontaneousStochasticity.Closed.StrongL2

/-! # Unconditional forms of the statements of the folder `Closed` -/

public section

namespace SpontaneousStochasticity.Closed

theorem closedCubeExitTransformStmt_holds : Interfaces.Closed.closedCubeExitTransformStmt :=
  @closedCubeExitTransformStmt_cond

theorem closedCubeStrongL2Stmt_holds : Interfaces.Closed.closedCubeStrongL2Stmt :=
  @closedCubeStrongL2Stmt_cond

theorem closedCubeStrongOperatorStmt_holds : Interfaces.Closed.closedCubeStrongOperatorStmt :=
  @closedCubeStrongOperatorStmt_cond

end SpontaneousStochasticity.Closed
