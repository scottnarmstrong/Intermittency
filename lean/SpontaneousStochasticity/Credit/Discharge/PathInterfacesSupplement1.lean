module

public import SpontaneousStochasticity.Interfaces.Killedgraph
public import SpontaneousStochasticity.Interfaces.Pathmod
public import SpontaneousStochasticity.Interfaces.Stopped
import SpontaneousStochasticity.Credit.Discharge.PathInterfaces1
import SpontaneousStochasticity.Credit.Pass3.Exports
import SpontaneousStochasticity.Killedgraph.Continuity
import SpontaneousStochasticity.Killedgraph.Graph
import SpontaneousStochasticity.Killedgraph.Resolvent
import SpontaneousStochasticity.PathModulus.FutureLaw
import SpontaneousStochasticity.Stopped.Characterization

/-! # Proofs of the statements on paths, second part -/

public section

namespace SpontaneousStochasticity.Killedgraph

theorem killedGraphResolventStmt_holds : Interfaces.Killedgraph.killedGraphResolventStmt := by
  exact @killedGraphResolventStmt_cond Invariance.dissInvarianceStmt_holds
    PathModulus.limitMarkovFutureLawStmt_cond

theorem killedGraphStmt_holds : Interfaces.Killedgraph.killedGraphStmt := by
  exact @killedGraphStmt_cond Current.currentsIiiStmt_holds Invariance.dissInvarianceStmt_holds
    PathModulus.limitMarkovFutureLawStmt_cond

theorem killedL2SemigroupExistsUniqueStmt_holds : Interfaces.Killedgraph.killedL2SemigroupExistsUniqueStmt := by
  exact @killedL2SemigroupExistsUniqueStmt_cond Invariance.dissInvarianceStmt_holds
    PathModulus.limitMarkovFutureLawStmt_cond

end SpontaneousStochasticity.Killedgraph

namespace SpontaneousStochasticity.PathModulus

theorem limitMarkovFutureLawStmt_holds : Interfaces.Pathmod.limitMarkovFutureLawStmt := by
  exact limitMarkovFutureLawStmt_cond

end SpontaneousStochasticity.PathModulus

namespace SpontaneousStochasticity.Stopped

theorem stoppedTestsStmt_holds : Interfaces.Stopped.stoppedTestsStmt := by
  exact @stoppedTestsStmt_cond Occupation.killedIdentificationStmt_holds
    PathModulus.limitMarkovFutureLawStmt_holds Killedgraph.killedGraphExitMeasurableStmt_holds
    Killedgraph.killedGraphSemigroupStmt_holds

end SpontaneousStochasticity.Stopped
