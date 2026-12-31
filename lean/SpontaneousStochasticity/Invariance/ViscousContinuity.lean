module

public import SpontaneousStochasticity.Viscous.Assembly.Law
import SpontaneousStochasticity.Viscous.Exist.Euclidean
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.Viscous.Kernel.Identification
import MarkovProcess.Trajectory.WeakContinuity
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Weak continuity of the canonical viscous path laws in the start -/

public section

namespace SpontaneousStochasticity.Invariance

open DivergenceFormProcess.Form DivergenceFormProcess.LiveRestriction
open Filter Homogenization MarkovProcess MeasureTheory Set TopologicalSpace Topology Viscous
open scoped ENNReal Topology

private theorem diss_tendsto_of_map_embedding {X Y ι : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [HasOuterApproxClosed Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} [l.IsCountablyGenerated] {e : X → Y} (he : IsEmbedding e)
    {m : ι → ProbabilityMeasure X} {p : ProbabilityMeasure X}
    (h : Tendsto (fun n => (m n).map e) l
      (𝓝 (p.map e))) :
    Tendsto m l (𝓝 p) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  obtain ⟨W, hW, rfl⟩ := he.isInducing.isOpen_iff.mp hU
  have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hW
  simpa only [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply he.continuous.measurable hW.measurableSet] using hh

/-- At fixed positive viscosity the Euclidean path law depends weakly
continuously on its starting point. -/
theorem diss_viscous_pathLaw_continuous {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : Ioi (0 : ℝ)) : Continuous (livePathLawFor hd hg j nu) := by
  let : NeZero d := ⟨by omega⟩
  let R := (viscousC0BarrierData hg j nu hd).resolvent
  let H := viscousExhaustionTailInput hg j nu hd
  let hreg := viscousOnePointRegular hg j nu hd
  have hcons : R.kernelSemigroup.IsConservative :=
    (viscous_kernel_identification hg j nu hd).1
  have heq : livePathLawFor hd hg j nu = livePathLaw hreg :=
    isViscousPathFamily_unique hd (livePathLawFor_isViscousPathFamily hd hg j nu)
      (livePathLaw_isViscousPathFamily hg j nu hd)
  rw [heq]
  let : MetricSpace (OnePoint (Vec d)) := hreg.metricSpace
  let : CompleteSpace (OnePoint (Vec d)) := hreg.completeSpace
  have hcoe : IsEmbedding ((↑) : Vec d → OnePoint (Vec d)) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding
  have he : IsEmbedding (livePath (d := d)) := by
    let e : C(Vec d, OnePoint (Vec d)) := ⟨_, hcoe.continuous⟩
    exact ContinuousMap.isEmbedding_postcomp e hcoe
  have hlocal := Algsuperdiff.Process.PositiveC0ContractiveResolvent.hasLocalKolmogorovMoments_of_variableResolventTail
    R.onePointResolvent R.isConservative_onePointKernelSemigroup
    H.phi_nonneg H.hasTail H.cutoff_nonneg H.budget_nonneg H.integral_le
    H.one_lt_timeExponent H.timeExponent_le_two H.cutoffGrowth_nonneg H.cutoff_pow_le
    (Algsuperdiff.Process.OnePoint.exhaustionMetricSpace_edist_pow_le H.rho H.continuous_rho H.rho_pos H.lipschitz_rho
      H.isCompact_superlevel H.rho_le_one)
  have hc := R.isFellerKernelSemigroup_onePointKernelSemigroup.continuous_pathLaw
    R.onePointKernelSemigroup R.isConservative_onePointKernelSemigroup
    (hlocal.toHasKolmogorovMoments R.isConservative_onePointKernelSemigroup)
  have hmap (x : Vec d) :
      (livePathLaw hreg x).map livePath =
        SubMarkovKernelSemigroup.IsConservative.pathLaw R.onePointKernelSemigroup
          R.isConservative_onePointKernelSemigroup (x : OnePoint (Vec d)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, livePathLaw_map_livePath hreg hcons]
    rfl
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (livePathLaw hreg) (𝓝 x) (𝓝 (livePathLaw hreg x))
  apply diss_tendsto_of_map_embedding he
  simp_rw [hmap]
  exact (hc.comp hcoe.continuous).tendsto x

end SpontaneousStochasticity.Invariance
