module

public import SpontaneousStochasticity.Interfaces.Occupation
import SpontaneousStochasticity.Occupation.NullThreshold.Main

/-! # The discounted null occupation estimate -/

public section

namespace SpontaneousStochasticity.Occupation

theorem occupationModulusNullOnOccupationStmt_holds :
    Interfaces.Occupation.occupationModulusNullOnOccupationStmt := by
  exact @occupationModulusNullOnOccupation_threshold

end SpontaneousStochasticity.Occupation
