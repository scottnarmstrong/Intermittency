module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
import MatrixChaos.Composition.Driver.Euler
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Measurability of the inverse flow and of its Jacobian

For every `ω` (not only almost surely), `ω ↦ φ_{s,t}(ω)⁻¹ x` and `ω ↦ E_{s,t}(x)` are measurable
for a flow `φ`. Approximate the preimage `y*` of `x` by dense-sequence points `q` with
`|φ(q) - x| < 1/(n+1)`: the first such point is a measurable function of `ω`, and it converges to
`y*` because `φ⁻¹` is continuous. The derivative is the limit of difference quotients.
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Every inverse flow value `Y_{s,t}(x)` is a random vector, for every `ω`. -/
theorem IsCompFlow.measurable_compInvFlow (hφ : IsCompFlow P W g φ) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : Measurable fun ω => compInvFlow φ s t ω x := by
  classical
  let D := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d))
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq _
  have hdiff := fun ω => hφ.diffeo s t hst ω
  have hcont (ω) : Continuous (φ s t ω) := (hdiff ω).1.continuous
  have hcinv (ω) : Continuous (compInvFlow φ s t ω) := (hdiff ω).2.2.continuous
  have hleft (ω) (y) : compInvFlow φ s t ω (φ s t ω y) = y :=
    Function.leftInverse_invFun (hdiff ω).2.1.1 y
  have hright (ω) (y) : φ s t ω (compInvFlow φ s t ω y) = y :=
    Function.rightInverse_invFun (hdiff ω).2.1.2 y
  have hex (n : ℕ) (ω : Ω) : ∃ k, ‖φ s t ω (D k) - x‖ < 1 / ((n : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnhds : (φ s t ω) ⁻¹' Metric.ball x (1 / ((n : ℝ) + 1)) ∈ 𝓝 (compInvFlow φ s t ω x) := by
      refine (hcont ω).continuousAt.preimage_mem_nhds ?_
      rw [hright]
      exact Metric.ball_mem_nhds _ hpos
    obtain ⟨k, hk⟩ := hD.exists_mem_open isOpen_interior
      ⟨_, mem_interior_iff_mem_nhds.2 hnhds⟩
    exact ⟨k, by simpa [dist_eq_norm] using interior_subset hk⟩
  let y (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) := D (Nat.find (hex n ω))
  have hy (n : ℕ) : Measurable (y n) := by
    refine (measurable_from_top (f := D)).comp (measurable_find (hex n) fun k => ?_)
    exact measurableSet_lt ((hφ.measurable s t (D k)).sub_const x).norm measurable_const
  refine measurable_of_tendsto_metrizable hy (tendsto_pi_nhds.2 fun ω => ?_)
  have hsmall (n : ℕ) : ‖φ s t ω (y n ω) - x‖ < 1 / ((n : ℝ) + 1) := Nat.find_spec (hex n ω)
  have hlim : Tendsto (fun n => φ s t ω (y n ω)) atTop (𝓝 x) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ => norm_nonneg _) (fun n => (hsmall n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have := ((hcinv ω).tendsto x).comp hlim
  simpa [Function.comp_def, hleft] using this

/-- A pointwise limit of difference quotients: the directional derivative at a fixed point of a
family of random differentiable maps is measurable. -/
private theorem measurable_fderiv_apply {f : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ∀ y, Measurable fun ω => f ω y)
    (hd : ∀ ω, DifferentiableAt ℝ (f ω) x) (v : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω => fderiv ℝ (f ω) x v := by
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp [u]; positivity⟩
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) ω => (u n)⁻¹ • (f ω (x + u n • v) - f ω x)) (fun n => ?_)
    (tendsto_pi_nhds.2 fun ω => ?_)
  · exact ((hf (x + u n • v)).sub (hf x)).const_smul (u n)⁻¹
  · have h1 : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 := (hd ω).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have := h2.tendsto_slope_zero.comp hu
    simpa [Function.comp_def] using this

/-- Every `E_{s,t}(x)` is a random matrix, for every `ω`. -/
theorem IsCompFlow.measurable_compE (hφ : IsCompFlow P W g φ) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : Measurable fun ω => compE φ s t ω x := by
  refine Matrix.measurable_iff.2 fun i j => ?_
  have h := measurable_fderiv_apply (f := fun ω => compInvFlow φ s t ω) (x := x)
    (hφ.measurable_compInvFlow hst) (fun ω => ((hφ.diffeo s t hst ω).2.2.differentiable one_ne_zero) x)
    (EuclideanSpace.single i 1)
  have := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.measurable.comp h
  simpa [compE, jacobian_eq_toMatrix_fderiv, LinearMap.toMatrix_apply, Matrix.transpose_apply,
    compInvFlow, Function.comp_def] using this

end MatrixChaos
