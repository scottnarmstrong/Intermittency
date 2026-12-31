module

public import SpontaneousStochasticity.Interfaces.Killedgraph
public import SpontaneousStochasticity.Interfaces.Current
public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Interfaces.Pathmod
import SpontaneousStochasticity.Killedgraph.Dirichlet
import SpontaneousStochasticity.Killedgraph.Resolvent

/-! # The equality case is the graph of the negative killed generator -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Homogenization MeasureTheory Resolvent Set TopologicalSpace
open Interfaces.Current Interfaces.Invariance Interfaces.Killedgraph
  Interfaces.Oplimit Interfaces.Pathmod

private theorem killedgraph_unit_shift_source {d : ℕ} (L : Vec d → PathLaw d)
    (Q : Opens (Vec d)) (u w : ScalarL2 (Q : Set (Vec d))) :
    isKilledGraphResolvent L Q 1 ((1 : ℝ) • u + w) u ↔ HasPathGeneratorValue L Q u (-w) := by
  unfold isKilledGraphResolvent
  rw [sub_add_eq_sub_sub, sub_self, zero_sub]

/-- The equality potential has source `w` exactly when the killed strong generator
takes the value `-w`. Conditional on `p.currents`(iii), `e.diss.invariance`, and `e.limit.markov`
(future law). -/
theorem killedGraphStmt_cond (h_current : currentsIiiStmt)
    (h_invariance : dissInvarianceStmt) (h_future : limitMarkovFutureLawStmt) :
    killedGraphStmt := by
  intro d _ hd gamma hg P cells Acc Aop Astar Adiss hA L hsign hsel hcompact hAcc hAAcc
    j hj reverse signed M u w
  let jreg : OmegaReg d gamma := ⟨j.1, hA j.2⟩
  let sample : OmegaReg d gamma := ⟨signed.1, hA signed.2⟩
  have hsample : (if reverse then killedNegateSample jreg else jreg) = sample := by
    cases reverse <;> rfl
  -- The current equality theorem needs its operator event inside the closed-cube event.
  -- Membership of this sample in the intersection follows from its selected event.
  have hj' : jreg.1 ∈ omegaCur gamma cells (Aop ∩ Acc) Astar Adiss := by
    exact ⟨⟨⟨hj.1.1.1, ⟨hj.1.1.2, hAAcc j.2⟩⟩, hj.1.2⟩, hj.2⟩
  obtain ⟨R, _, hR, _⟩ :=
    killedgraph_dirichlet_limit hd hg hAcc sample (hAAcc signed.2) M ⟨1, zero_lt_one⟩
  have hR' : Interfaces.Closed.isStrongKilledResolventLimit hg
      (if reverse then killedNegateSample jreg else jreg) 0 ((3 : ℝ) ^ M.val) ⟨1, zero_lt_one⟩ R := by
    rw [hsample]
    exact hR
  have hcurr : IsEqualityCasePotential hg (if reverse then killedNegateSample jreg else jreg) u w ↔
      u = R ((1 : ℝ) • u + w) :=
    h_current d hd gamma hg P cells Acc (Aop ∩ Acc) Astar Adiss
      hAcc inter_subset_right jreg hj' reverse M 1 zero_lt_one R hR' u w
  rw [hsample] at hcurr
  have hGraph : isKilledGraphResolvent (L signed) (triadicCube d M) 1 ((1 : ℝ) • u + w) u ↔
      u = R ((1 : ℝ) • u + w) :=
    (killedGraphResolventStmt_cond h_invariance h_future
      d hd gamma hg P cells Acc Aop Astar Adiss hA L hsign hsel hcompact hAcc hAAcc
      j hj reverse M 1 zero_lt_one R hR).2.2.2 ((1 : ℝ) • u + w) u
  exact hcurr.trans (hGraph.symm.trans (killedgraph_unit_shift_source _ _ u w))

end SpontaneousStochasticity.Killedgraph
