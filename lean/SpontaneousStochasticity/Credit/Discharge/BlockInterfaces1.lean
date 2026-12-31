module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Interfaces.Energygood
import SpontaneousStochasticity.Blocksetup.CoarsePoincare
import SpontaneousStochasticity.Blocksetup.ContractionEnergy
import SpontaneousStochasticity.Blocksetup.ContractionShells
import SpontaneousStochasticity.Blocksetup.ForcingHolder
import SpontaneousStochasticity.Blocksetup.Gauges
import SpontaneousStochasticity.Energygood.BaseEllipticity
import SpontaneousStochasticity.Energygood.Event
import SpontaneousStochasticity.Energygood.GoodTail
import SpontaneousStochasticity.Energygood.Local
import SpontaneousStochasticity.Energygood.Oscillation

/-! # Proofs of the statements on blocks -/

public section

namespace SpontaneousStochasticity.Blocksetup

theorem cgPoincareStmt_disch : Interfaces.Blocksetup.cgPoincareStmt := by
  exact cgPoincareStmt_cond

theorem contractionEnergyStmt_disch : Interfaces.Blocksetup.contractionEnergyStmt := by
  exact contractionEnergyStmt_cond

theorem contractionShellsStmt_disch : Interfaces.Blocksetup.contractionShellsStmt := by
  exact contractionShellsStmt_cond

theorem forcingHolderGaugeStmt_disch : Interfaces.Blocksetup.forcingHolderGaugeStmt := by
  exact forcingHolderGaugeStmt_cond

theorem forcingHolderStmt_disch : Interfaces.Blocksetup.forcingHolderStmt := by
  exact forcingHolderStmt_cond

theorem sensitivityBlockBlockStmt_disch : Interfaces.Blocksetup.sensitivityBlockBlockStmt := by
  exact sensitivityBlockBlockStmt_cond

end SpontaneousStochasticity.Blocksetup

namespace SpontaneousStochasticity.Energygood

theorem blockEventStmt_holds : Interfaces.Energygood.blockEventStmt := by
  exact blockEventStmt_cond

theorem blockGoodIStmt_holds : Interfaces.Energygood.blockGoodIStmt := by
  exact blockGoodIStmt_cond

theorem blockGoodTailStmt_holds : Interfaces.Energygood.blockGoodTailStmt := by
  exact blockGoodTailStmt_cond

theorem blockLocalStmt_holds : Interfaces.Energygood.blockLocalStmt := by
  exact blockLocalStmt_cond

theorem blockOscStmt_holds : Interfaces.Energygood.blockOscStmt := by
  exact blockOscStmt_cond

end SpontaneousStochasticity.Energygood
