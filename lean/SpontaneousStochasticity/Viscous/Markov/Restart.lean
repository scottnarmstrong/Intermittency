module

public import SpontaneousStochasticity.Viscous.Markov.Law
public import SpontaneousStochasticity.Frozen.Defs.IsStrongMarkovPathFamily
import SpontaneousStochasticity.Viscous.Markov.Stopping

/-!
# Strong Markov property of the descended viscous laws

Lift the raw stopping time and its event through the live path embedding,
apply the compactified finite-part restart theorem, and descend the identity
of measures.
-/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open MarkovProcess.SubMarkovKernelSemigroup
open scoped ENNReal NNReal

variable {d : ℕ} {R : PositiveC0ContractiveResolvent (Vec d)} (hreg : R.OnePointRegular)

private theorem livePathLaw_restart (hcons : R.kernelSemigroup.IsConservative)
    (x : Vec d) (tau : ContinuousPath (Vec d) → WithTop NNReal)
    (htau : IsStoppingTime ContinuousPath.canonicalFiltration tau)
    (A : Set (ContinuousPath (Vec d))) (hA : MeasurableSet[htau.measurableSpace] A) :
    let mu := (livePathLaw hreg x).toMeasure.restrict (A ∩ {w | tau w < ⊤})
    mu.map (fun w => ContinuousPath.shift ((tau w).untopD 0) w) =
      mu.bind (fun w => (livePathLaw hreg (w ((tau w).untopD 0))).toMeasure) := by
  let := hreg.metricSpace
  let := hreg.completeSpace
  obtain ⟨sigma, hsigma, B, hB, htime, hevent⟩ := exists_livePath_stoppingTime_lift htau hA
  let mu := (livePathLaw hreg x).toMeasure.restrict (A ∩ {w | tau w < ⊤})
  let nu := (onePointProcess hreg (x : OnePoint (Vec d))).restrict (B ∩ {w | sigma w < ⊤})
  let sh (w : ContinuousPath (Vec d)) := ContinuousPath.shift ((tau w).untopD 0) w
  let sh₁ (w : ContinuousPath (OnePoint (Vec d))) := ContinuousPath.shift ((sigma w).untopD 0) w
  let restart (w : ContinuousPath (Vec d)) :=
    (livePathLaw hreg (w ((tau w).untopD 0))).toMeasure
  let restart₁ (w : ContinuousPath (OnePoint (Vec d))) :=
    onePointProcess hreg (w ((sigma w).untopD 0))
  change mu.map sh = mu.bind restart
  have he := livePath_measurableEmbedding (d := d)
  have heB : MeasurableSet (B ∩ {w | sigma w < ⊤}) :=
    hsigma.measurableSpace_le _ (hB.inter (StoppingTime.measurableSet_stoppingTime_lt_top hsigma))
  have hnu : nu = mu.map livePath := by
    dsimp only [nu, mu]
    rw [← livePathLaw_map_livePath hreg hcons x, Measure.restrict_map he.measurable heB, hevent]
  have hsh : Measurable sh := ContinuousPath.measurable_shift_untopD_stoppingTime tau htau
  have hsh₁ : Measurable sh₁ := ContinuousPath.measurable_shift_untopD_stoppingTime sigma hsigma
  have hr : Measurable restart :=
    (measurable_subtype_coe.comp (measurable_livePathLaw hreg)).comp
      (ContinuousPath.measurable_eval_untopD_stoppingTime tau htau)
  have hr₁ : Measurable restart₁ := (onePointProcess hreg).measurable.comp
    (ContinuousPath.measurable_eval_untopD_stoppingTime sigma hsigma)
  have hcompact : nu.map sh₁ = nu.bind restart₁ := by
    have hFeller := R.isFellerKernelSemigroup_onePointKernelSemigroup
    simpa only [nu, sh₁, restart₁, onePointProcess, Kernel.coe_comap, Function.comp_def] using!
      hFeller.continuousProcess_restrict_map_shift_stoppingTime_lt_top R.onePointKernelSemigroup
        R.isConservative_onePointKernelSemigroup hreg.kolmogorovRegular
        (x : OnePoint (Vec d)) sigma hsigma B hB
  apply he.map_injective
  calc
    (mu.map sh).map livePath = nu.map sh₁ := by
      rw [hnu, Measure.map_map he.measurable hsh, Measure.map_map hsh₁ he.measurable]
      congr 1
      funext w
      apply ContinuousPath.ext
      intro t
      simp only [Function.comp_apply, livePath_apply, sh, sh₁, ContinuousPath.shift_apply, htime]
    _ = nu.bind restart₁ := hcompact
    _ = (mu.bind restart).map livePath := by
      ext1 S hS
      have hm : Measurable (fun w ↦ restart₁ w S) := (Measure.measurable_coe hS).comp hr₁
      rw [hnu, Measure.bind_apply hS hr₁.aemeasurable, lintegral_map hm he.measurable,
        Measure.map_apply he.measurable hS, Measure.bind_apply (he.measurable hS) hr.aemeasurable]
      apply lintegral_congr
      intro w
      rw [← Measure.map_apply he.measurable hS]
      change onePointProcess hreg (livePath w ((sigma (livePath w)).untopD 0)) S =
        ((livePathLaw hreg (w ((tau w).untopD 0))).toMeasure.map livePath) S
      rw [htime, livePath_apply, livePathLaw_map_livePath hreg hcons]

/-- At every live start the descended law has the prescribed marginals and
satisfies the finite-part restart identity on the raw stopped sigma-algebra. -/
theorem livePathLaw_isStrongMarkov (hcons : R.kernelSemigroup.IsConservative) :
    IsStrongMarkovPathFamily (livePathLaw hreg) R.kernelSemigroup :=
  ⟨measurable_livePathLaw hreg, hcons, livePathLaw_starts hreg hcons,
    livePathLaw_map_eval hreg hcons, livePathLaw_restart hreg hcons⟩

end SpontaneousStochasticity.Viscous
