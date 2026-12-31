module

public import SpontaneousStochasticity.Viscous.Markov.Descent
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.Process
import MarkovProcess.Kernel.OnePointKilled

/-! # The descended viscous law and its one-time marginals -/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open MarkovProcess.SubMarkovKernelSemigroup
open scoped ENNReal NNReal

variable {d : ℕ} {R : PositiveC0ContractiveResolvent (Vec d)} (hreg : R.OnePointRegular)

private theorem measurable_liveCoe : Measurable ((↑) : Vec d → OnePoint (Vec d)) :=
  OnePoint.continuous_coe.measurable

private noncomputable def descendedKernel : Kernel (Vec d) (ContinuousPath (Vec d)) :=
  letI := hreg.metricSpace
  letI := hreg.completeSpace
  (Kernel.comap (onePointProcess hreg) ((↑) : Vec d → OnePoint (Vec d))
    measurable_liveCoe).map descendLivePath

private instance : IsMarkovKernel (descendedKernel hreg) := by
  let := hreg.metricSpace
  let := hreg.completeSpace
  let := (onePointProcess_spec hreg).1
  unfold descendedKernel
  exact Kernel.IsMarkovKernel.map _ descendLivePath_spec.1

/-- The probability law of the Euclidean path obtained from the compactified process. -/
noncomputable def livePathLaw (x : Vec d) : PathLaw d :=
  ⟨descendedKernel hreg x, inferInstance⟩

theorem measurable_livePathLaw : Measurable (livePathLaw hreg) :=
  (descendedKernel hreg).measurable.subtype_mk

theorem livePathLaw_toMeasure (x : Vec d) :
    letI := hreg.metricSpace
    letI := hreg.completeSpace
    (livePathLaw hreg x).toMeasure = (onePointProcess hreg (x : OnePoint (Vec d))).map
      descendLivePath := by
  let := hreg.metricSpace
  let := hreg.completeSpace
  change descendedKernel hreg x = _
  rw [descendedKernel, Kernel.map_apply _ descendLivePath_spec.1, Kernel.comap_apply]

theorem livePathLaw_map_livePath (hcons : R.kernelSemigroup.IsConservative) (x : Vec d) :
    letI := hreg.metricSpace
    letI := hreg.completeSpace
    (livePathLaw hreg x).toMeasure.map livePath = onePointProcess hreg (x : OnePoint (Vec d)) := by
  let := hreg.metricSpace
  let := hreg.completeSpace
  let mu := onePointProcess hreg (x : OnePoint (Vec d))
  rw [livePathLaw_toMeasure, Measure.map_map livePath_measurableEmbedding.measurable
    descendLivePath_spec.1]
  change mu.map (livePath ∘ descendLivePath) = mu
  calc
    _ = mu.map id := by
      apply Measure.map_congr
      filter_upwards [onePointProcess_ae_stays_live hreg hcons x] with w hw
      exact descendLivePath_spec.2.2 w ((ContinuousPath.exitTime_eq_top_iff _ _).mp hw)
    _ = mu := Measure.map_id

theorem livePathLaw_map_eval (hcons : R.kernelSemigroup.IsConservative) (t : NNReal)
    (x : Vec d) :
    (livePathLaw hreg x).toMeasure.map (ContinuousPath.eval t) = R.kernelSemigroup t x := by
  let := hreg.metricSpace
  let := hreg.completeSpace
  have he : MeasurableEmbedding ((↑) : Vec d → OnePoint (Vec d)) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hev : Measurable (ContinuousPath.eval (alpha := Vec d) t) :=
    ContinuousPath.measurable_coordinateProcess t
  have hec : Measurable (ContinuousPath.eval (alpha := OnePoint (Vec d)) t) :=
    ContinuousPath.measurable_coordinateProcess t
  have hm := R.isFellerKernelSemigroup_onePointKernelSemigroup.continuousProcess_map_eval_nnreal
    R.onePointKernelSemigroup R.isConservative_onePointKernelSemigroup hreg.kolmogorovRegular t
  apply he.map_injective
  calc
    ((livePathLaw hreg x).toMeasure.map (ContinuousPath.eval t)).map
        ((↑) : Vec d → OnePoint (Vec d)) =
        ((livePathLaw hreg x).toMeasure.map livePath).map (ContinuousPath.eval t) := by
      rw [Measure.map_map he.measurable hev,
        Measure.map_map hec
          livePath_measurableEmbedding.measurable]
      congr 1
    _ = R.onePointKernelSemigroup t (x : OnePoint (Vec d)) := by
      rw [livePathLaw_map_livePath hreg hcons x]
      rw [← Kernel.map_apply _ hec]
      exact congrArg (fun (K : Kernel (OnePoint (Vec d)) (OnePoint (Vec d))) ↦ K (↑x)) hm
    _ = (R.kernelSemigroup t x).map ((↑) : Vec d → OnePoint (Vec d)) := by
      rw [R.onePointKernelSemigroup_apply_coe, hcons t x, tsub_self, zero_smul, add_zero]

theorem livePathLaw_starts (hcons : R.kernelSemigroup.IsConservative) (x : Vec d) :
    (livePathLaw hreg x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1 := by
  have he := livePathLaw_map_eval hreg hcons 0 x
  rw [R.kernelSemigroup.zero, Kernel.id_apply] at he
  have hs : MeasurableSet ({x} : Set (Vec d)) := measurableSet_singleton x
  have hx := congrArg (fun (m : Measure (Vec d)) ↦ m {x}) he
  have hme : Measurable (ContinuousPath.eval (alpha := Vec d) 0) :=
    ContinuousPath.measurable_coordinateProcess 0
  rw [Measure.map_apply hme hs, Measure.dirac_apply' _ hs,
    Set.indicator_of_mem (Set.mem_singleton x)] at hx
  exact hx

end SpontaneousStochasticity.Viscous
