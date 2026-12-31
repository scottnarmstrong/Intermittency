module

public import SpontaneousStochasticity.Interfaces.Killedgraph
public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Interfaces.Pathmod
import SpontaneousStochasticity.Killedgraph.Continuity
import SpontaneousStochasticity.Killedgraph.Density
import SpontaneousStochasticity.Killedgraph.Dirichlet
import SpontaneousStochasticity.Killedgraph.Laplace
import SpontaneousStochasticity.Killedgraph.Occupation
import SpontaneousStochasticity.Killedgraph.Selected
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Mathlib.MeasureTheory.Function.L2Space

/-! # Identification of the killed L² Laplace and Dirichlet resolvents -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Homogenization MarkovProcess.Semigroup MeasureTheory Set TopologicalSpace
open Interfaces.Invariance Interfaces.Killedgraph Interfaces.Pathmod
open scoped BoundedContinuousFunction NNReal RealInnerProductSpace

/-- All-start compact tests determine the operator on the dense L² test carrier,
so the Dirichlet limit is the Laplace resolvent and inverts the shifted path generator.
Conditional on `e.diss.invariance` and `e.limit.markov` (future law). -/
theorem killedGraphResolventStmt_cond (h_invariance : dissInvarianceStmt)
    (h_future : limitMarkovFutureLawStmt) :
    killedGraphResolventStmt := by
  intro d _ hd gamma hg P cells Acc Aop Astar Adiss hA L hsign hsel hcompact hAcc hAAcc
    j hj reverse signed M Q H lam hlam R hR
  let shift : PositiveShift := ⟨lam, hlam⟩
  let μ : Measure (Vec d) := volume.restrict (Q : Set (Vec d))
  let : IsFiniteMeasure μ :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)).isFiniteMeasure_restrict_volume
  let sample : OmegaReg d gamma := ⟨signed.1, hA signed.2⟩
  have hsample : sample.1 ∈ Acc := hAAcc signed.2
  obtain ⟨D, hnorm, hD, hrep⟩ := killedgraph_dirichlet_limit hd hg hAcc sample hsample M shift
  have heq : R = D := killedgraph_dirichlet_unique hg sample M shift hR hD
  subst D
  have hL := measurable_killedgraph_selectedLaw hd hg (hsel signed)
  have hInv := killedgraph_selected_invariance_cond h_invariance hd hg hA L hsign hcompact signed
  have hPoint := killedgraph_resolvent_pointwise hd hg hA L hsel signed M lam hlam
  have hIdentify (S : ℝ≥0 → H →L[ℝ] H) (hS : isKilledL2Semigroup (L signed) Q S) :
      (killedgraphSemigroupBundle hS).resolvent shift = R := by
    let T := killedgraphSemigroupBundle hS
    have hClosed : IsClosed {g : H | T.resolvent shift g = R g} :=
      isClosed_eq (T.resolvent shift).continuous R.continuous
    have hSub : {g : H | ∃ f : C(Vec d, ℝ),
        HasCompactSupport f ∧ tsupport (⇑f) ⊆ (Q : Set (Vec d)) ∧ g =ᵐ[μ] f} ⊆
        {g : H | T.resolvent shift g = R g} := by
      rintro g ⟨f, hf, hSupp, hgf⟩
      obtain ⟨u, hu⟩ := killedgraph_dirichlet_test_exists hd hg hAcc sample hsample M shift f
      let F : Vec d →ᵇ ℝ :=
        (⟨f, hf⟩ : CompactlySupportedContinuousMap (Vec d) ℝ).toBoundedContinuousFunction
      change T.resolvent shift g = R g
      apply ext_inner_left ℝ
      intro v
      rw [killedgraph_laplace_pairing (L signed) hL hInv Q T
        (fun a => (hS.2.2.2 a).2) shift F g v hgf.symm, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hrep f u hSupp hu g hgf, ae_restrict_mem Q.isOpen.measurableSet]
        with x hx hxQ
      rw [Real.inner_apply, hx, hPoint f u hf hSupp hu x hxQ]
      rfl
    ext g : 1
    exact closure_minimal hSub hClosed (killedgraph_dense_compact_tests Q g)
  refine ⟨hPoint, hnorm, ?_, ?_⟩
  · intro S hS f g
    let T := killedgraphSemigroupBundle hS
    refine ⟨?_, ?_⟩
    · exact killedgraph_laplace_integrable T shift f
    · exact (killedgraph_resolvent_eq_laplace T shift f).symm.trans
        (DFunLike.congr_fun (hIdentify S hS) f)
  · intro f u
    obtain ⟨S, hS, _⟩ := killedL2SemigroupExistsUniqueStmt_cond h_invariance h_future
      d hd gamma hg cells Aop Astar Adiss hA L hsign hsel hcompact j hj reverse M
    have h := killedgraph_resolvent_iff (killedgraphSemigroupBundle hS)
      (fun a => (hS.2.2.2 a).2) shift f u
    rw [hIdentify S hS] at h
    exact h

end SpontaneousStochasticity.Killedgraph
