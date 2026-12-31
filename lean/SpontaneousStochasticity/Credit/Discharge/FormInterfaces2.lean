module

public import SpontaneousStochasticity.Interfaces.Scalar
import SpontaneousStochasticity.Credit.Discharge.FormInterfaces1
import SpontaneousStochasticity.Credit.Discharge.PathInterfaces1
import SpontaneousStochasticity.Scalar.Orbits
import SpontaneousStochasticity.Scalar.Scalar
import SpontaneousStochasticity.Scalar.StrongLimit
import SpontaneousStochasticity.Scalar.Uniqueness

/-! # Proofs of the statements on forms -/

public section

namespace SpontaneousStochasticity.Scalar

theorem dissipationIStmt_holds : Interfaces.Scalar.dissipationIStmt := by
  exact @dissipationIStmt_cond Invariance.dissInvarianceIiStmt_holds
    Energyform.dissResolventStmt_holds Energyform.dissCutoffStmt_holds
    Energyform.dissTestExtensionStmt_holds

theorem dissipationIiStmt_holds : Interfaces.Scalar.dissipationIiStmt := by
  exact @dissipationIiStmt_cond Invariance.dissInvarianceIiStmt_holds

theorem dissipationOrbitsStmt_holds : Interfaces.Scalar.dissipationOrbitsStmt := by
  exact @dissipationOrbitsStmt_cond Invariance.dissInvarianceIiStmt_holds
    Energyform.dissResolventStmt_holds

theorem dissipationStmt_holds : Interfaces.Scalar.dissipationStmt := by
  exact @dissipationStmt_cond Invariance.dissInvarianceIiStmt_holds
    Energyform.dissResolventStmt_holds Energyform.dissCutoffStmt_holds
    Energyform.dissTestExtensionStmt_holds

theorem dissipationUniquenessStmt_holds : Interfaces.Scalar.dissipationUniquenessStmt := by
  exact @dissipationUniquenessStmt_cond Energyform.dissCutoffStmt_holds
    Energyform.dissTestExtensionStmt_holds

theorem energyIdentityStmt_holds : Interfaces.Scalar.energyIdentityStmt := by
  exact @energyIdentityStmt_cond Invariance.dissInvarianceIiStmt_holds
    Energyform.dissResolventStmt_holds

theorem scalarStmt_holds : Interfaces.Scalar.scalarStmt := by
  exact @scalarStmt_cond Invariance.dissInvarianceIiStmt_holds Energyform.dissResolventStmt_holds
    Energyform.dissCutoffStmt_holds Energyform.dissTestExtensionStmt_holds

end SpontaneousStochasticity.Scalar
