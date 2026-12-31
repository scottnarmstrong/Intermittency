module

public import SpontaneousStochasticity.Interfaces.Pathmod
import SpontaneousStochasticity.Credit.Discharge.OccupationThreshold
import SpontaneousStochasticity.PathModulus.Polarity

/-! # Proofs of the statements on paths, second part -/

public section

namespace SpontaneousStochasticity.PathModulus

theorem occupationModulusIvStmt_holds : Interfaces.Pathmod.occupationModulusIvStmt := by
  exact @occupationModulusIvStmt_cond Occupation.occupationModulusNullOnOccupationStmt_holds

end SpontaneousStochasticity.PathModulus
