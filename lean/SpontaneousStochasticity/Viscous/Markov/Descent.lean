module

public import SpontaneousStochasticity.Frozen.Defs.PathLaw
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.LiveRestrictionMarginals
import MarkovProcess.Kernel.OnePointKilled

/-! # The Euclidean paths in the one-point path space -/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.LiveRestriction Homogenization MarkovProcess Set
open scoped NNReal

/-- The embedding of Euclidean paths by pointwise inclusion into the compactification. -/
@[expose] noncomputable def livePath {d : ℕ} :
    ContinuousPath (Vec d) → ContinuousPath (OnePoint (Vec d)) :=
  pathPostcomp (liveEmbedding (Vec d))

theorem livePath_apply {d : ℕ} (w : ContinuousPath (Vec d)) (t : NNReal) :
    livePath w t = (w t : OnePoint (Vec d)) := by
  rw [livePath, pathPostcomp_apply, liveEmbedding_apply]

theorem livePath_measurableEmbedding {d : ℕ} :
    MeasurableEmbedding (livePath (d := d)) := by
  apply (continuous_pathPostcomp (liveEmbedding (Vec d))).measurableEmbedding
  intro u v huv
  exact ContinuousPath.ext fun t ↦ OnePoint.coe_injective
    (by simpa only [pathPostcomp_apply, liveEmbedding_apply] using congrArg (fun w : ContinuousPath _ ↦ w t) huv)

theorem mem_range_livePath {d : ℕ} (w : ContinuousPath (OnePoint (Vec d))) :
    w ∈ range (livePath (d := d)) ↔
      ∀ t : NNReal, w t ∈ range ((↑) : Vec d → OnePoint (Vec d)) := by
  constructor
  · rintro ⟨v, rfl⟩ t
    exact ⟨v t, (livePath_apply v t).symm⟩
  · intro hw
    let e := MarkovProcess.PositiveC0ContractiveResolvent.onePointLiveHomeomorph (X := Vec d)
    let v : ContinuousPath (Vec d) :=
      ⟨fun t ↦ e.symm ⟨w t, hw t⟩,
        e.symm.continuous.comp (w.continuous.subtype_mk hw)⟩
    refine ⟨v, ContinuousPath.ext fun t ↦ ?_⟩
    rw [livePath_apply]
    change ((e.symm ⟨w t, hw t⟩ : Vec d) : OnePoint (Vec d)) = w t
    exact congrArg Subtype.val (e.apply_symm_apply ⟨w t, hw t⟩)

/-- The inverse on live paths, extended by the zero path elsewhere. -/
@[expose] noncomputable def descendLivePath {d : ℕ} :
    ContinuousPath (OnePoint (Vec d)) → ContinuousPath (Vec d) :=
  Function.extend livePath id (fun _ ↦ ContinuousMap.const NNReal 0)

theorem descendLivePath_spec {d : ℕ} :
    Measurable (descendLivePath (d := d)) ∧
      (∀ w : ContinuousPath (Vec d), descendLivePath (livePath w) = w) ∧
      (∀ w : ContinuousPath (OnePoint (Vec d)),
        (∀ t : NNReal, w t ∈ range ((↑) : Vec d → OnePoint (Vec d))) →
          livePath (descendLivePath w) = w) := by
  have he := livePath_measurableEmbedding (d := d)
  have hleft (w : ContinuousPath (Vec d)) : descendLivePath (livePath w) = w :=
    he.injective.extend_apply _ _ w
  refine ⟨he.measurable_extend measurable_id measurable_const, hleft, ?_⟩
  intro w hw
  obtain ⟨v, rfl⟩ := (mem_range_livePath w).2 hw
  rw [hleft]

end SpontaneousStochasticity.Viscous
