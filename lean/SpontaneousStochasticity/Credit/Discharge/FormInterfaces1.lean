module

public import SpontaneousStochasticity.Interfaces.Energyform
public import SpontaneousStochasticity.Interfaces.Gain
import SpontaneousStochasticity.Compare.InterfaceFields
import SpontaneousStochasticity.Compare.InterfaceTail
import SpontaneousStochasticity.Energyform.Cutoff
import SpontaneousStochasticity.Energyform.EnergyIdentity
import SpontaneousStochasticity.Energyform.Resolvent
import SpontaneousStochasticity.Energyform.TestExtension
import SpontaneousStochasticity.Energyform.WeakEquation
import SpontaneousStochasticity.Gain.ActiveVarianceInterface
import SpontaneousStochasticity.Gain.Contraction
import SpontaneousStochasticity.Gain.Derivative
import SpontaneousStochasticity.Gain.FluxInterface
import SpontaneousStochasticity.Invariance.InviscidL2

/-! # Proofs of the statements on forms -/

public section

namespace SpontaneousStochasticity.Energyform

theorem dissCutoffStmt_holds : Interfaces.Energyform.dissCutoffStmt := by
  exact dissCutoffStmt_cond

theorem dissResolventEnergyStmt_holds : Interfaces.Energyform.dissResolventEnergyStmt := by
  exact dissResolventEnergyStmt_cond

theorem dissResolventStmt_holds : Interfaces.Energyform.dissResolventStmt := by
  exact @dissResolventStmt_cond Invariance.dissInvarianceIiStmt_cond

theorem dissTestExtensionStmt_holds : Interfaces.Energyform.dissTestExtensionStmt := by
  exact dissTestExtensionStmt_cond

theorem dissWeakResolventStmt_holds : Interfaces.Energyform.dissWeakResolventStmt := by
  exact dissWeakResolventStmt_cond

end SpontaneousStochasticity.Energyform

namespace SpontaneousStochasticity.Gain

theorem comparisonContractionStmt_holds : Interfaces.Gain.comparisonContractionStmt := by
  exact @comparisonContractionStmt_cond Compare.comparisonFieldPropertiesStmt_holds
    Compare.comparisonTailStmt_holds Compare.comparisonFieldVarianceStmt_holds

theorem comparisonDerivativeStmt_holds : Interfaces.Gain.comparisonDerivativeStmt := by
  exact @comparisonDerivativeStmt_cond Compare.comparisonFieldPropertiesStmt_holds

theorem comparisonGainActiveVarianceStmt_disch : Interfaces.Gain.comparisonGainActiveVarianceStmt := by
  exact comparisonGainActiveVarianceStmt_cond

theorem comparisonGainFluxEnergyStmt_holds : Interfaces.Gain.comparisonGainFluxEnergyStmt := by
  exact @comparisonGainFluxEnergyStmt_cond Compare.comparisonFieldPropertiesStmt_holds

end SpontaneousStochasticity.Gain
