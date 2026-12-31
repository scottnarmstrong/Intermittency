module

public import SpontaneousStochasticity.Frozen.Defs.PathLaw
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import MarkovProcess
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! # Finite coordinate observations separate continuous path laws -/

public section

namespace SpontaneousStochasticity.Stopped

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction NNReal

/-- Bounded continuous product tests at finitely many times determine the path law. -/
theorem stopped_pathLaw_eq_of_coordinate_products {d : ℕ} (μ ν : PathLaw d)
    (h : ∀ (I : Finset ℝ≥0) (f : I → Vec d →ᵇ ℝ),
      (∫ w, ∏ i : I, f i (w i.1) ∂μ.toMeasure) =
        ∫ w, ∏ i : I, f i (w i.1) ∂ν.toMeasure) :
    μ = ν := by
  let K (ρ : PathLaw d) := Kernel.const Unit ρ.toMeasure
  have heq : K μ = K ν := by
    apply Kernel.eq_of_map_denseFiniteEvaluation_eq
    intro I
    let J := SubMarkovKernelSemigroup.denseTimePhysicalSet I
    let ev := ContinuousPath.finsetEvaluation (alpha := Vec d) J
    have hm : Measurable ev :=
      Measurable.of_eval fun i => ContinuousPath.measurable_coordinateProcess i.1
    have hmap : μ.toMeasure.map ev = ν.toMeasure.map ev := by
      let F (ρ : PathLaw d) := ρ.toMeasure.map (fun w => (ev w, ()))
      let : IsFiniteMeasure (F μ) := Measure.isFiniteMeasure_map _ _
      let : IsFiniteMeasure (F ν) := Measure.isFiniteMeasure_map _ _
      have hF : F μ = F ν := by
        apply Measure.ext_of_integral_prod_mul_boundedContinuousFunction
        intro f g
        have hc : Continuous (fun p : (J → Vec d) × Unit =>
            (∏ i : J, f i (p.1 i)) * g p.2) :=
          (continuous_finsetProd _ fun i _ => (f i).continuous.comp
            ((continuous_apply i).comp continuous_fst)).mul (g.continuous.comp continuous_snd)
        change (∫ p, _ ∂μ.toMeasure.map (fun w => (ev w, ()))) =
          ∫ p, _ ∂ν.toMeasure.map (fun w => (ev w, ()))
        rw [integral_map (hm.prodMk measurable_const).aemeasurable hc.aestronglyMeasurable,
          integral_map (hm.prodMk measurable_const).aemeasurable hc.aestronglyMeasurable]
        simp only [integral_mul_const, ev, ContinuousPath.finsetEvaluation, ContinuousPath.finiteEvaluation, h J f]
      have hfst := congrArg (Measure.map Prod.fst) hF
      simpa only [F, Measure.map_map measurable_fst (hm.prodMk measurable_const), Function.comp_def]
        using hfst
    change (Kernel.const Unit μ.toMeasure).map ev = (Kernel.const Unit ν.toMeasure).map ev
    simp only [Kernel.map_const _ hm]
    exact congrArg (Kernel.const Unit) hmap
  exact Subtype.ext (congrArg (fun κ : Kernel Unit (ContinuousPath (Vec d)) => κ ()) heq)

end SpontaneousStochasticity.Stopped
