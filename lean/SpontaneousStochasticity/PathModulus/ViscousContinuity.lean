module

public import SpontaneousStochasticity.Viscous.Assembly.Law
import SpontaneousStochasticity.Viscous.Live.Process
import SpontaneousStochasticity.Viscous.Markov.Law
import SpontaneousStochasticity.Viscous.Kernel.Identification
import SpontaneousStochasticity.Viscous.Exist.Euclidean
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import MarkovProcess.Trajectory.WeakContinuity
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Weak continuity of the viscous path law in its starting point -/

public section

namespace SpontaneousStochasticity.PathModulus

open Algsuperdiff.Process DivergenceFormProcess.Form DivergenceFormProcess.LiveRestriction
open Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

private theorem pathModulus_continuous_of_embedded_law {S A B : Type*}
    [TopologicalSpace S] [FirstCountableTopology S]
    [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] [HasOuterApproxClosed A]
    [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B] [HasOuterApproxClosed B]
    {e : A → B} (he : IsEmbedding e) (heM : Measurable e) {P : S → ProbabilityMeasure A}
    {Q : S → ProbabilityMeasure B} (hQ : Continuous Q)
    (hmap : ∀ x, (P x).toMeasure.map e = (Q x).toMeasure) : Continuous P := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  obtain ⟨U, hU, rfl⟩ := he.isInducing.isOpen_iff.mp hG
  have hh (z : S) : (Q z).toMeasure U = (P z).toMeasure (e ⁻¹' U) := by
    rw [← hmap, Measure.map_apply heM hU.measurableSet]
  simpa only [hh] using ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (hQ.continuousAt (x := x)) hU

private theorem pathModulus_continuous_compactified {d : ℕ} [NeZero d]
    {R : PositiveC0ContractiveResolvent (Vec d)}
    (H : WholeSpaceVariableExhaustionResolventTailInput R) :
    let hreg := H.toOnePointRegular
    letI := hreg.metricSpace
    letI := hreg.completeSpace
    Continuous (SubMarkovKernelSemigroup.IsConservative.pathLaw R.onePointKernelSemigroup
      R.isConservative_onePointKernelSemigroup) := by
  intro hreg
  let : MetricSpace (OnePoint (Vec d)) := hreg.metricSpace
  let : CompleteSpace (OnePoint (Vec d)) := hreg.completeSpace
  have hm := PositiveC0ContractiveResolvent.hasLocalKolmogorovMoments_of_variableResolventTail
    R.onePointResolvent R.isConservative_onePointKernelSemigroup
    H.phi_nonneg H.hasTail H.cutoff_nonneg H.budget_nonneg H.integral_le H.one_lt_timeExponent
    H.timeExponent_le_two H.cutoffGrowth_nonneg H.cutoff_pow_le
    (OnePoint.exhaustionMetricSpace_edist_pow_le H.rho H.continuous_rho H.rho_pos H.lipschitz_rho
      H.isCompact_superlevel H.rho_le_one)
  change Continuous (SubMarkovKernelSemigroup.IsConservative.pathLaw R.onePointKernelSemigroup
    R.isConservative_onePointKernelSemigroup)
  exact R.isFellerKernelSemigroup_onePointKernelSemigroup.continuous_pathLaw
    R.onePointKernelSemigroup R.isConservative_onePointKernelSemigroup
    (hm.toHasKolmogorovMoments R.isConservative_onePointKernelSemigroup)

/-- Positive-viscosity Feller path laws depend weakly continuously on the start.
Use the uniform moment bound on the compactification and then transport the
weak convergence along the embedding of live paths. -/
theorem viscousPathLawFor_continuous {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) :
    Continuous (Viscous.livePathLawFor hd hg j nu) := by
  let : NeZero d := ⟨by omega⟩
  let H := Viscous.viscousExhaustionTailInput hg j nu hd
  let hreg := H.toOnePointRegular
  let : MetricSpace (OnePoint (Vec d)) := hreg.metricSpace
  let : CompleteSpace (OnePoint (Vec d)) := hreg.completeSpace
  let : MeasurableSpace (ContinuousPath (OnePoint (Vec d))) := borel _
  let : BorelSpace (ContinuousPath (OnePoint (Vec d))) := ⟨rfl⟩
  let R := (Viscous.viscousC0BarrierData hg j nu hd).resolvent
  let P := SubMarkovKernelSemigroup.IsConservative.pathLaw R.onePointKernelSemigroup
    R.isConservative_onePointKernelSemigroup
  have hP : Continuous (fun x : Vec d => P (x : OnePoint (Vec d))) :=
    (pathModulus_continuous_compactified H).comp OnePoint.continuous_coe
  have he : IsEmbedding (Viscous.livePath (d := d)) :=
    ContinuousMap.isEmbedding_postcomp (liveEmbedding (Vec d)) OnePoint.isOpenEmbedding_coe.isEmbedding
  refine pathModulus_continuous_of_embedded_law he Viscous.livePath_measurableEmbedding.measurable hP ?_
  intro x
  rw [Viscous.isViscousPathFamily_unique hd (Viscous.livePathLawFor_isViscousPathFamily hd hg j nu)
    (Viscous.livePathLaw_isViscousPathFamily hg j nu hd)]
  exact Viscous.livePathLaw_map_livePath hreg (Viscous.viscous_kernel_identification hg j nu hd).1 x

end SpontaneousStochasticity.PathModulus
