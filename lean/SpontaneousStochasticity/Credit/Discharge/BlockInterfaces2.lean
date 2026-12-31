module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Blocksetup.ContractionGain
import SpontaneousStochasticity.Credit.Discharge.FormInterfaces1
import SpontaneousStochasticity.Credit.Gain

/-! # Proofs of the statements on blocks -/

public section

namespace SpontaneousStochasticity.Blocksetup

theorem contractionGainStmt_holds : Interfaces.Blocksetup.contractionGainStmt := by
  exact @contractionGainStmt_cond Gain.comparisonContractionStmt_holds
    Gain.comparisonGainActiveVarianceStmt_holds

end SpontaneousStochasticity.Blocksetup
