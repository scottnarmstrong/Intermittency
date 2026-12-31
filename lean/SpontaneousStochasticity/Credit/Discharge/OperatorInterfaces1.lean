module

public import SpontaneousStochasticity.Interfaces.Closed
public import SpontaneousStochasticity.Interfaces.Smoothrate
public import SpontaneousStochasticity.Interfaces.Strongrate
public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Closed.ClosedCube
import SpontaneousStochasticity.Closed.ExitTransform
import SpontaneousStochasticity.Closed.StrongL2
import SpontaneousStochasticity.Credit.TrimSmoothrate
import SpontaneousStochasticity.Smoothrate.Event
import SpontaneousStochasticity.Smoothrate.Smoothing
import SpontaneousStochasticity.Strongrate.Exports
import SpontaneousStochasticity.Strongrate.HolderMoments
import SpontaneousStochasticity.Strongrate.SignedPairing
import SpontaneousStochasticity.Strongrate.StrongRate
import SpontaneousStochasticity.Twoform.Adjoint
import SpontaneousStochasticity.Twoform.Form
import SpontaneousStochasticity.Twoform.Formula
import SpontaneousStochasticity.Twoform.Legendre
import SpontaneousStochasticity.Twoform.Rate
import SpontaneousStochasticity.Twoform.SquareRoot
import SpontaneousStochasticity.Twoform.TwoLoads

/-! # Proofs of the statements on operators -/

public section

namespace SpontaneousStochasticity.Closed

theorem closedCubeExitTransformStmt_disch : Interfaces.Closed.closedCubeExitTransformStmt := by
  exact closedCubeExitTransformStmt_cond

theorem closedCubeStmt_holds : Interfaces.Closed.closedCubeStmt := by
  exact @closedCubeStmt_cond Strongrate.holderMomentsStmt_holds Strongrate.strongRateStmt_holds

theorem closedCubeStrongL2Stmt_disch : Interfaces.Closed.closedCubeStrongL2Stmt := by
  exact closedCubeStrongL2Stmt_cond

theorem closedCubeStrongOperatorStmt_disch : Interfaces.Closed.closedCubeStrongOperatorStmt := by
  exact closedCubeStrongOperatorStmt_cond

end SpontaneousStochasticity.Closed

namespace SpontaneousStochasticity.Smoothrate

theorem operatorRateEventStmt_holds : Interfaces.Smoothrate.operatorRateEventStmt := by
  exact @operatorRateEventStmt_cond Strongrate.strongRateSignedPairingStmt_holds

theorem smoothingStmt_disch : Interfaces.Smoothrate.smoothingStmt := by
  exact smoothingStmt_cond

end SpontaneousStochasticity.Smoothrate

namespace SpontaneousStochasticity.Strongrate

theorem holderMomentsStmt_disch : Interfaces.Strongrate.holderMomentsStmt := by
  exact holderMomentsStmt_cond

theorem strongRateSignedPairingStmt_disch : Interfaces.Strongrate.strongRateSignedPairingStmt := by
  exact strongRateSignedPairingStmt_cond

theorem strongRateStmt_disch : Interfaces.Strongrate.strongRateStmt := by
  exact strongRateStmt_cond

end SpontaneousStochasticity.Strongrate

namespace SpontaneousStochasticity.Twoform

theorem closedCubeStrongAdjointStmt_disch : Interfaces.Twoform.closedCubeStrongAdjointStmt := by
  exact closedCubeStrongAdjointStmt_cond

theorem legendreStmt_disch : Interfaces.Twoform.legendreStmt := by
  exact legendreStmt_cond

theorem loadsFormStmt_disch : Interfaces.Twoform.loadsFormStmt := by
  exact loadsFormStmt_cond

theorem loadsFormulaStmt_disch : Interfaces.Twoform.loadsFormulaStmt := by
  exact loadsFormulaStmt_cond

theorem loadsRateStmt_disch : Interfaces.Twoform.loadsRateStmt := by
  exact loadsRateStmt_cond

theorem positiveSquareRootExistsUniqueStmt_disch : Interfaces.Twoform.positiveSquareRootExistsUniqueStmt := by
  exact positiveSquareRootExistsUniqueStmt_cond

theorem twoLoadsStmt_disch : Interfaces.Twoform.twoLoadsStmt := by
  exact twoLoadsStmt_cond

end SpontaneousStochasticity.Twoform

namespace SpontaneousStochasticity.Smoothrate

theorem operatorRateStmt_holds : Interfaces.Smoothrate.operatorRateStmt := by
  exact @operatorRateStmt_cond2 Strongrate.strongRateSignedPairingStmt_holds

end SpontaneousStochasticity.Smoothrate
