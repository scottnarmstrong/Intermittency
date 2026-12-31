module

public import Algsuperdiff.Assumptions.ShellField.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Metrizable.Uniformity

/-!
# The shell space is Polish and standard Borel

*The intermittent field* takes the shells with values in a Polish space
(`sections/08-weighted.tex:200`). The carrier `Algsuperdiff.Frozen.Assumptions.ShellField d` is the
subset of `C(Vec d, Mat d) × C(Vec d, Vec d →L Mat d) × C(Vec d, Vec d →L Vec d →L Mat d)`
(compact-open topology) cut out by two derivative relations and skew-symmetry. The relations are
closed: `HasFDerivAt` passes to the locally uniform limit
(`hasFDerivAt_of_tendstoUniformlyOnFilter`). The three factors are Polish, being spaces of
continuous maps from `Vec d` into finite-dimensional normed spaces.

The measurable space of `ShellField d` is the Borel σ-algebra of the compact-open topology
(`shellFieldBorelSpace`), so the instances below give `StandardBorelSpace (ShellField d)` and
`StandardBorelSpace (ℤ → ShellField d)` for the existing instances.
-/

public section

open Filter Topology Algsuperdiff.Frozen.Assumptions Homogenization TopologicalSpace
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.Exports

private theorem polish_of_finite (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module.Finite ℝ E] : PolishSpace E := by
  have : ProperSpace E := inferInstance
  have : SecondCountableTopology E := inferInstance
  infer_instance

private theorem polish_clm (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module.Finite ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module.Finite ℝ F] :
    PolishSpace (E →L[ℝ] F) := by
  let := ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := F)
  let := ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
    (E := E) (F := F)
  exact polish_of_finite _

private theorem polish_cm (X Y : Type*) [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [SigmaCompactSpace X] [TopologicalSpace Y] [PolishSpace Y] :
    PolishSpace C(X, Y) := by
  let := upgradeIsCompletelyMetrizable Y
  infer_instance

private theorem isClosed_setOf_hasFDerivAt {Z E F : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Z → C(E, F)} {f' : Z → C(E, E →L[ℝ] F)} (hf : Continuous f)
    (hf' : Continuous f') : IsClosed {z | ∀ x, HasFDerivAt (f z) (f' z x) x} := by
  set S := {z | ∀ x, HasFDerivAt (f z) (f' z x) x}
  refine isClosed_of_closure_subset fun z hz x ↦ ?_
  have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have h1 : Tendsto f (𝓝[S] z) (𝓝 (f z)) := (hf.tendsto z).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f' (𝓝[S] z) (𝓝 (f' z)) := (hf'.tendsto z).mono_left nhdsWithin_le_nhds
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun n y ↦ f n y) (f' := fun n y ↦ f' n y)
    (l := 𝓝[S] z) ((tendstoLocallyUniformly_iff_filter.mp
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp h2)) x) ?_ ?_
  · exact (eventually_mem_nhdsWithin.prod_inl (𝓝 x)).mono fun n hn ↦ hn n.2
  · exact Eventually.of_forall fun y ↦
      ((continuous_eval_const y).tendsto (f z)).comp h1

/-- The set of triples forming a shell field is closed in the compact-open product. -/
private theorem isClosed_shellField (d : ℕ) :
    IsClosed {p : ShellAmbient d | (∀ x, HasFDerivAt p.1 (p.2.1 x) x) ∧
      (∀ x, HasFDerivAt p.2.1 (p.2.2 x) x) ∧ ∀ x i j, p.1 x i j = -p.1 x j i} := by
  refine (isClosed_setOf_hasFDerivAt continuous_fst
    (continuous_fst.comp continuous_snd)).inter
    ((isClosed_setOf_hasFDerivAt (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)).inter ?_)
  have hc (x : Vec d) (i j : Fin d) : Continuous fun p : ShellAmbient d ↦ p.1 x i j :=
    (continuous_apply j).comp ((continuous_apply i).comp ((continuous_eval_const x).comp continuous_fst))
  have h : IsClosed (⋂ (x : Vec d) (i : Fin d) (j : Fin d), {p : ShellAmbient d | p.1 x i j = -p.1 x j i}) :=
    isClosed_iInter fun x ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (hc x i j) (hc x j i).neg
  have e : (⋂ (x : Vec d) (i : Fin d) (j : Fin d), {p : ShellAmbient d | p.1 x i j = -p.1 x j i}) =
      {p : ShellAmbient d | ∀ x i j, p.1 x i j = -p.1 x j i} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e] at h
  exact h

private theorem polish_shellAmbient (d : ℕ) : PolishSpace (ShellAmbient d) := by
  have h1 : PolishSpace (Mat d) := polish_of_finite _
  have h2 : PolishSpace (Vec d →L[ℝ] Mat d) := polish_clm (Vec d) (Mat d)
  have h3 : PolishSpace (Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :=
    @polish_clm (Vec d) (Vec d →L[ℝ] Mat d) _ _ _ _ _ (by exact ContinuousLinearMap.instModuleFinite)
  have := polish_cm (Vec d) (Mat d)
  have := polish_cm (Vec d) (Vec d →L[ℝ] Mat d)
  have := polish_cm (Vec d) (Vec d →L[ℝ] (Vec d →L[ℝ] Mat d))
  infer_instance

/-- The shell space is Polish (`sections/08-weighted.tex:200`), for the compact-open topology. -/
instance shellField_polishSpace (d : ℕ) : PolishSpace (ShellField d) :=
  haveI := polish_shellAmbient d
  (isClosed_shellField d).polishSpace

/-- The shell space is a standard Borel space for its Borel σ-algebra. -/
instance shellField_standardBorelSpace (d : ℕ) : StandardBorelSpace (ShellField d) :=
  inferInstance

/-- Sequences of shells form a standard Borel space for the product σ-algebra. -/
instance shellField_standardBorelSpace_int (d : ℕ) : StandardBorelSpace (ℤ → ShellField d) :=
  inferInstance

end AnomalousScaling.Exports
