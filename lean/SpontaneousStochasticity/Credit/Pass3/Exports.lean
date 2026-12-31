module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Interfaces.Occupation
import SpontaneousStochasticity.Blocksetup.ForcingHolder
import SpontaneousStochasticity.Event.CenteredExit
import SpontaneousStochasticity.Event.Covariance
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Event.Occupation
import SpontaneousStochasticity.Event.SelectedProperties
import SpontaneousStochasticity.Event.SelectionPremises
import SpontaneousStochasticity.Event.Threshold
import SpontaneousStochasticity.Occupation.Identification

/-! # Unconditional forms of the statements on the block setup, the limit events and the occupation -/

public section

namespace SpontaneousStochasticity.Blocksetup

theorem forcingHolderStmt_holds : Interfaces.Blocksetup.forcingHolderStmt :=
  forcingHolderStmt_cond

end SpontaneousStochasticity.Blocksetup

namespace SpontaneousStochasticity.Event

theorem centeredExitEventExistsStmt_holds : Interfaces.Event.centeredExitEventExistsStmt :=
  centeredExitEventExistsStmt_cond

theorem limitCovarianceBStmt_holds : Interfaces.Event.limitCovarianceBStmt :=
  limitCovarianceBStmt_cond

theorem limitCovarianceCStmt_holds : Interfaces.Event.limitCovarianceCStmt :=
  limitCovarianceCStmt_cond

theorem limitCovarianceAStmt_holds : Interfaces.Event.limitCovarianceAStmt :=
  limitCovarianceAStmt_cond

theorem occupationModulusOccEventStmt_holds : Interfaces.Event.occupationModulusOccEventStmt :=
  occupationModulusOccEventStmt_cond

theorem selectionMeasurableStmt_holds : Interfaces.Event.selectionMeasurableStmt :=
  selectionMeasurableStmt_cond

theorem selectionIStmt_holds : Interfaces.Event.selectionIStmt :=
  selectionIStmt_cond

theorem limitEventStmt_holds : Interfaces.Event.limitEventStmt :=
  limitEventStmt_cond

theorem selectionEventStmt_holds : Interfaces.Event.selectionEventStmt :=
  selectionEventStmt_cond

end SpontaneousStochasticity.Event

namespace SpontaneousStochasticity.Occupation

theorem killedIdentificationStmt_holds : Interfaces.Occupation.killedIdentificationStmt :=
  killedIdentificationStmt_cond

theorem occupationModulusIStmt_holds : Interfaces.Occupation.occupationModulusIStmt :=
  occupationModulusIStmt_cond

end SpontaneousStochasticity.Occupation
