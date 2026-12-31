module

public import SpontaneousStochasticity.Interfaces.Killedgraph
public import SpontaneousStochasticity.Killedgraph.Operator
public import SpontaneousStochasticity.Killedgraph.PathKernel
import SpontaneousStochasticity.Credit.Discharge.PathInterfaces1
import SpontaneousStochasticity.Credit.Discharge.PathInterfacesSupplement1
import SpontaneousStochasticity.Killedgraph.Continuity
import SpontaneousStochasticity.Killedgraph.Graph
import SpontaneousStochasticity.Killedgraph.Resolvent

/-! # Killed graph and semigroup composition -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open Interfaces.Event Interfaces.Invariance Interfaces.Pathmod
open scoped ENNReal NNReal ProbabilityTheory

variable {d : ℕ}

theorem killedGraphResolventStmt_holds_disch2 : Interfaces.Killedgraph.killedGraphResolventStmt := by
  exact @killedGraphResolventStmt_cond Invariance.dissInvarianceStmt_holds
    PathModulus.limitMarkovFutureLawStmt_holds

theorem killedGraphStmt_holds_disch2 : Interfaces.Killedgraph.killedGraphStmt := by
  exact @killedGraphStmt_cond Current.currentsIiiStmt_holds Invariance.dissInvarianceStmt_holds
    PathModulus.limitMarkovFutureLawStmt_holds

theorem killedL2SemigroupExistsUniqueStmt_holds_disch2 : Interfaces.Killedgraph.killedL2SemigroupExistsUniqueStmt := by
  exact @killedL2SemigroupExistsUniqueStmt_cond Invariance.dissInvarianceStmt_holds
    PathModulus.limitMarkovFutureLawStmt_holds

theorem killedgraphEndpointKernel_add_disch2
    (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {A : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hsel : selectedOnEvent hd hg hA L)
    (hcompact : ∀ j : A, Interfaces.Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j))
    (j : A) (hL : Measurable (L j)) (Q : Opens (Vec d)) (s t : ℝ≥0) :
    killedgraphEndpointKernel (L j) hL Q (s + t) =
      (killedgraphEndpointKernel (L j) hL Q t).comp
        (killedgraphEndpointKernel (L j) hL Q s) := by
  exact @killedgraphEndpointKernel_add_cond d PathModulus.limitMarkovFutureLawStmt_holds hd gamma hg
    A hA L hsel hcompact j hL Q s t

theorem killedgraphOperator_add_disch2
    (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {A : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hsel : selectedOnEvent hd hg hA L)
    (hcompact : ∀ j : A, Interfaces.Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j))
    (j : A) (hL : Measurable (L j)) (hInv : hasDissipationLebesgueInvariance (L j))
    (Q : Opens (Vec d)) (s t : ℝ≥0) :
    killedgraphOperator (L j) hL hInv Q (s + t) =
      (killedgraphOperator (L j) hL hInv Q s).comp (killedgraphOperator (L j) hL hInv Q t) := by
  exact @killedgraphOperator_add_cond d PathModulus.limitMarkovFutureLawStmt_holds hd gamma hg A hA L
    hsel hcompact j hL hInv Q s t

end SpontaneousStochasticity.Killedgraph
