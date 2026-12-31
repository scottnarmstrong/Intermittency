module

public import SpontaneousStochasticity.Brown.Path
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# Brownian laws on continuous paths are determined by pre-Brownian finite-dimensional laws

The canonical coordinate process of MarkovProcess's `brownianMotion 0` is a Mathlib
`IsPreBrownianReal` process (`llgauss_isPreBrownianReal_brownianMotion`), and a probability measure
on `ContinuousPath ℝ` under which the coordinate process is pre-Brownian equals
`brownianMotion 0` (`llgauss_eq_brownianMotion`): continuous paths are determined by their values on
the dense rational times, and a measure on the product space by its finite-dimensional marginals.
-/

public section

open MeasureTheory ProbabilityTheory MarkovProcess
open scoped NNReal

namespace LagrangianIntermittency.Brownian

/-- The coordinate process of `brownianMotion 0` is a pre-Brownian motion in Mathlib's sense. -/
theorem llgauss_isPreBrownianReal_brownianMotion :
    IsPreBrownianReal (fun (t : ℝ≥0) (w : ContinuousPath ℝ) ↦ w t) (brownianMotion 0) := by
  have h := isBrownianReal_brownianMotion 0
  refine HasIndepIncrements.isPreBrownianReal_of_hasLaw (fun t ↦ ?_) ?_
  · simpa only [sub_zero] using h.hasLaw_eval t
  · intro n t ht
    simpa only [sub_zero] using hasIndepIncrements_brownianMotion 0 n t ht

/-- A probability measure on `ContinuousPath ℝ` under which the coordinate process is pre-Brownian
is `brownianMotion 0`. -/
theorem llgauss_eq_brownianMotion {μ : Measure (ContinuousPath ℝ)} [IsProbabilityMeasure μ]
    (hμ : IsPreBrownianReal (fun (t : ℝ≥0) (w : ContinuousPath ℝ) ↦ w t) μ) :
    μ = brownianMotion 0 := by
  have h2 := llgauss_isPreBrownianReal_brownianMotion
  apply MarkovProcess.Measure.map_denseRestriction_injective
  apply MarkovProcess.Measure.eq_of_map_finiteRestriction_eq
  intro I
  let J : Finset ℝ≥0 := I.map DenseTime.castOrderEmbedding.toEmbedding
  let r : (J → ℝ) → (I → ℝ) := fun v i ↦ v ⟨DenseTime.castOrderEmbedding i.1, by simp [J]⟩
  have hr : Measurable r := measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  have hJ : Measurable (fun (w : ContinuousPath ℝ) (t : J) ↦ w t) :=
    measurable_pi_iff.2 fun t ↦ ContinuousPath.measurable_coordinateProcess t
  have hcomp : I.restrict ∘ ContinuousPath.denseRestriction =
      r ∘ (fun (w : ContinuousPath ℝ) (t : J) ↦ w t) := rfl
  rw [Measure.map_map (Finset.measurable_restrict I) ContinuousPath.measurable_denseRestriction,
    Measure.map_map (Finset.measurable_restrict I) ContinuousPath.measurable_denseRestriction,
    hcomp, ← Measure.map_map hr hJ, ← Measure.map_map hr hJ]
  exact congrArg (Measure.map r) (((hμ.hasLaw J).map_eq).trans ((h2.hasLaw J).map_eq).symm)

end LagrangianIntermittency.Brownian
