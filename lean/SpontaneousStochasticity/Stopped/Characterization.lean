module

public import SpontaneousStochasticity.Stopped.FiniteDimensional
import SpontaneousStochasticity.Stopped.Separation

/-! # The stopped tests characterize the selected law at each start -/

public section

namespace SpontaneousStochasticity.Stopped

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open Interfaces.Closed Interfaces.Event Interfaces.Gridselect Interfaces.Killedgraph
open Interfaces.Occupation Interfaces.Oplimit Interfaces.Pathmod
open scoped BoundedContinuousFunction Distributions NNReal

/-- The selected path law is the unique solution of the stopped tests. The inputs at
a point of the current event are e.killed.identification, `e.limit.markov` (future law),
`l.killed.graph` (exit measurable) and `l.killed.graph` (semigroup). -/
theorem stoppedTestsStmt_cond (h_killed : killedIdentificationStmt)
    (h_future : limitMarkovFutureLawStmt) (h_exit : killedGraphExitMeasurableStmt)
    (h_semigroup : killedGraphSemigroupStmt) :
    Interfaces.Stopped.stoppedTestsStmt := by
  classical
  intro d _ hd gamma hg P cells Acc Aop Astar Adiss hA L hsign hsel huni
    hAcc hStarAcc j hj reverse x signed represents
  constructor
  · intro M _ lam hlam f
    exact stopped_potential_existsUnique hd hg hAcc ⟨signed.1, hA signed.2⟩
      (hStarAcc signed.2) M ⟨lam, hlam⟩ ⟨f, f.continuous⟩
  intro Solves
  have hStart := stopped_selected_starts hd hg (hsel signed) x
  refine ⟨⟨hStart, ?_⟩, ?_⟩
  · intro M _ lam hlam f u hu
    exact stopped_existence_cond h_killed h_future h_exit hd hg hA L hsel huni signed x M hlam f u hu
  · intro law hlaw
    apply stopped_pathLaw_eq_of_coordinate_products law (L signed x)
    intro I f
    let g (i : ℝ≥0) : Vec d →ᵇ ℝ := if hi : i ∈ I then f ⟨i, hi⟩ else 0
    have h := stopped_finite_dimensional_cond h_killed h_future h_exit h_semigroup hd hg
      cells Acc Aop Astar Adiss hAcc hStarAcc hA L hsign hsel huni j hj reverse x law hlaw.1
      hlaw.2 I (fun i => ⇑(g i)) (fun i => (g i).continuous.measurable)
      (fun i => ⟨‖g i‖, (g i).norm_coe_le_norm⟩)
    have hprod (w : ContinuousPath (Vec d)) : (∏ i ∈ I, g i (w i)) = ∏ i : I, f i (w i.1) := by
      rw [← Finset.prod_attach]
      apply Finset.prod_congr rfl
      intro i _
      simp only [g, dite_eq_left i.2]
    simpa only [hprod] using h

end SpontaneousStochasticity.Stopped
