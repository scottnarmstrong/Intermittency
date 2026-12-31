module


public import SpontaneousStochasticity.Interfaces.Gain
import SpontaneousStochasticity.Gain.ActiveVarianceInterface

/-! # Unconditional forms of the statements of the folder `Gain` -/

public section

namespace SpontaneousStochasticity.Gain

theorem comparisonGainActiveVarianceStmt_holds : Interfaces.Gain.comparisonGainActiveVarianceStmt :=
  @comparisonGainActiveVarianceStmt_cond

end SpontaneousStochasticity.Gain
