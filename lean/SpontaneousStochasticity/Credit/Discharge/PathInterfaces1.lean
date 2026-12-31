module

public import SpontaneousStochasticity.Interfaces.Current
public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Interfaces.Gridselect
public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Interfaces.Killedgraph
public import SpontaneousStochasticity.Interfaces.Markov
public import SpontaneousStochasticity.Interfaces.Occupation
public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Interfaces.Reversal
public import SpontaneousStochasticity.Interfaces.Tailroot
public import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Credit.TrimSelection
import SpontaneousStochasticity.Current.CurrentsI
import SpontaneousStochasticity.Current.LimitDivergence
import SpontaneousStochasticity.Current.ResolventInputs
import SpontaneousStochasticity.CurrentOperatorLimit.Event
import SpontaneousStochasticity.CurrentOperatorLimit.OperatorRate
import SpontaneousStochasticity.Event.CenteredExit
import SpontaneousStochasticity.Event.Covariance
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Event.Occupation
import SpontaneousStochasticity.Event.SelectedProperties
import SpontaneousStochasticity.Event.SelectionPremises
import SpontaneousStochasticity.Event.Threshold
import SpontaneousStochasticity.Invariance.InviscidL2
import SpontaneousStochasticity.Invariance.InviscidMeasure
import SpontaneousStochasticity.Killedgraph.Exit
import SpontaneousStochasticity.Killedgraph.Kernel
import SpontaneousStochasticity.Markov.Assembly
import SpontaneousStochasticity.Markov.Duality
import SpontaneousStochasticity.Markov.Feller
import SpontaneousStochasticity.Markov.LimitMarkov
import SpontaneousStochasticity.Markov.Selection
import SpontaneousStochasticity.Occupation.Identification
import SpontaneousStochasticity.Reversal.FixedMoments
import SpontaneousStochasticity.Reversal.Mean
import SpontaneousStochasticity.Reversal.Moments
import SpontaneousStochasticity.SelectionGrid.GridEvent
import SpontaneousStochasticity.SelectionGrid.Hull
import SpontaneousStochasticity.SelectionGrid.Scales
import SpontaneousStochasticity.TailsTheorem.Dilation
import SpontaneousStochasticity.TailsTheorem.Upper
import SpontaneousStochasticity.Tight.Event

/-! # Proofs of the statements on paths -/

public section

namespace SpontaneousStochasticity.Current

theorem currentsIStmt_holds : Interfaces.Current.currentsIStmt := by
  exact @currentsIStmt_cond CurrentOperatorLimit.operatorRateLemmaStmt_cond

theorem currentsIiiStmt_holds : Interfaces.Current.currentsIiiStmt := by
  exact currentsIiiStmt_cond

theorem currentsLimitDivergenceStmt_holds : Interfaces.Current.currentsLimitDivergenceStmt := by
  exact currentsLimitDivergenceStmt_cond

end SpontaneousStochasticity.Current

namespace SpontaneousStochasticity.CurrentOperatorLimit

theorem currentsBoundedViscositiesStmt_holds : Interfaces.Oplimit.currentsBoundedViscositiesStmt := by
  exact currentsBoundedViscositiesStmt_cond

theorem currentsEventStmt_holds : Interfaces.Oplimit.currentsEventStmt := by
  exact currentsEventStmt_cond

theorem operatorRateLemmaStmt_holds : Interfaces.Oplimit.operatorRateLemmaStmt := by
  exact operatorRateLemmaStmt_cond

end SpontaneousStochasticity.CurrentOperatorLimit

namespace SpontaneousStochasticity.Event

theorem centeredExitEventExistsStmt_disch : Interfaces.Event.centeredExitEventExistsStmt := by
  exact centeredExitEventExistsStmt_cond

theorem introDualityLebesgueStmt_holds : Interfaces.Event.introDualityLebesgueStmt := by
  exact @introDualityLebesgueStmt_cond Markov.selectionDualityStmt_holds

theorem limitCovarianceAStmt_disch : Interfaces.Event.limitCovarianceAStmt := by
  exact limitCovarianceAStmt_cond

theorem limitCovarianceBStmt_disch : Interfaces.Event.limitCovarianceBStmt := by
  exact limitCovarianceBStmt_cond

theorem limitCovarianceCStmt_disch : Interfaces.Event.limitCovarianceCStmt := by
  exact limitCovarianceCStmt_cond

theorem limitEventStmt_disch : Interfaces.Event.limitEventStmt := by
  exact limitEventStmt_cond

theorem mainUniformLPStmt_holds : Interfaces.Event.mainUniformLPStmt := by
  exact @mainUniformLPStmt_cond Markov.selectionCompactUniformStmt_holds

theorem occupationModulusOccEventStmt_disch : Interfaces.Event.occupationModulusOccEventStmt := by
  exact occupationModulusOccEventStmt_cond

theorem selectionEventStmt_disch : Interfaces.Event.selectionEventStmt := by
  exact selectionEventStmt_cond

theorem selectionIStmt_disch : Interfaces.Event.selectionIStmt := by
  exact selectionIStmt_cond

theorem selectionIiStmt_holds : Interfaces.Event.selectionIiStmt := by
  exact @selectionIiStmt_cond Markov.selectionCompactUniformStmt_holds
    Markov.selectionFellerStmt_holds

theorem selectionIii_disch : Interfaces.Event.introDualityLebesgueStmt := by
  exact @selectionIii_cond Markov.selectionDualityStmt_holds

theorem selectionMeasurableStmt_disch : Interfaces.Event.selectionMeasurableStmt := by
  exact selectionMeasurableStmt_cond

end SpontaneousStochasticity.Event

namespace SpontaneousStochasticity.Invariance

theorem dissInvarianceIiStmt_holds : Interfaces.Invariance.dissInvarianceIiStmt := by
  exact dissInvarianceIiStmt_cond

theorem dissInvarianceStmt_holds : Interfaces.Invariance.dissInvarianceStmt := by
  exact dissInvarianceStmt_cond

theorem ideasCurrentsSemigroupsStmt_holds : Interfaces.Invariance.ideasCurrentsSemigroupsStmt := by
  exact ideasCurrentsSemigroupsStmt_cond

end SpontaneousStochasticity.Invariance

namespace SpontaneousStochasticity.Killedgraph

theorem killedGraphExitMeasurableStmt_holds : Interfaces.Killedgraph.killedGraphExitMeasurableStmt := by
  exact killedGraphExitMeasurableStmt_cond

theorem killedGraphSemigroupStmt_holds : Interfaces.Killedgraph.killedGraphSemigroupStmt := by
  exact killedGraphSemigroupStmt_cond

end SpontaneousStochasticity.Killedgraph

namespace SpontaneousStochasticity.Markov

theorem limitMarkovStmt_disch : Interfaces.Markov.limitMarkovStmt := by
  exact @limitMarkovStmt_cond LimitSelection.selectionLemmaStmt_holds

theorem selectionCompactUniformStmt_disch : Interfaces.Markov.selectionCompactUniformStmt := by
  exact @selectionCompactUniformStmt_cond LimitSelection.selectionLemmaStmt_holds

theorem selectionDualityStmt_disch : Interfaces.Markov.selectionDualityStmt := by
  exact @selectionDualityStmt_cond LimitSelection.selectionLemmaStmt_holds
    LimitSelection.selectionIdentificationStmt_holds

theorem selectionFellerStmt_disch : Interfaces.Markov.selectionFellerStmt := by
  exact @selectionFellerStmt_cond LimitSelection.selectionLemmaStmt_holds

end SpontaneousStochasticity.Markov

namespace SpontaneousStochasticity.Occupation

theorem killedIdentificationStmt_disch : Interfaces.Occupation.killedIdentificationStmt := by
  exact killedIdentificationStmt_cond

theorem occupationModulusIStmt_disch : Interfaces.Occupation.occupationModulusIStmt := by
  exact occupationModulusIStmt_cond

end SpontaneousStochasticity.Occupation

namespace SpontaneousStochasticity.Reversal

theorem bulkNormalizedMeanStmt_holds : Interfaces.Reversal.bulkNormalizedMeanStmt := by
  exact @bulkNormalizedMeanStmt_cond TailsTheorem.tailsQuenchedUpperStmt_cond

theorem limitMomentsFixedStmt_disch : Interfaces.Reversal.limitMomentsFixedStmt := by
  exact limitMomentsFixedStmt_cond

theorem limitMomentsStmt_disch : Interfaces.Reversal.limitMomentsStmt := by
  exact limitMomentsStmt_cond

theorem reversalEnvironmentStmt_holds : Interfaces.Reversal.reversalEnvironmentStmt := by
  exact @reversalEnvironmentStmt_cond TailsTheorem.tailsQuenchedUpperStmt_cond

end SpontaneousStochasticity.Reversal

namespace SpontaneousStochasticity.SelectionGrid

theorem limitKmStmt_disch : Interfaces.Gridselect.limitKmStmt := by
  exact limitKmStmt_cond

theorem selectionGridEventStmt_disch : Interfaces.Gridselect.selectionGridEventStmt := by
  exact selectionGridEventStmt_cond

theorem selectionSymmetryHullStmt_disch : Interfaces.Gridselect.selectionSymmetryHullStmt := by
  exact selectionSymmetryHullStmt_cond

end SpontaneousStochasticity.SelectionGrid

namespace SpontaneousStochasticity.TailsTheorem

theorem tailsIiStmt_holds : Interfaces.Tailroot.tailsIiStmt := by
  exact tailsIiStmt_cond

theorem tailsQuenchedUpperStmt_holds : Interfaces.Tailroot.tailsQuenchedUpperStmt := by
  exact tailsQuenchedUpperStmt_cond

end SpontaneousStochasticity.TailsTheorem

namespace SpontaneousStochasticity.Tight

theorem omegaTightStmt_disch : Interfaces.Tight.omegaTightStmt := by
  exact omegaTightStmt_cond

end SpontaneousStochasticity.Tight
