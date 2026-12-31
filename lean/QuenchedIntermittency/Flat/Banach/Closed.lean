module

public import QuenchedIntermittency.Frozen.Defs.SkewC2
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # `SkewC2` is a closed subspace of the C² triples

`skewC2Submodule d` is closed in the sup-normed product `C2Triple d`: skew-symmetry is a pointwise closed
condition, and the two derivative relations pass to uniform limits
(`hasFDerivAt_of_tendstoUniformlyOnFilter`). Hence `SkewC2 d` is a Banach space, and it is separable because
`C2Triple d` is second countable (`ContinuousMap.secondCountableTopology`).
Source: `sections/01-statements.tex:162-168` (e.AN.space), `07:45-49`. -/

public section

open Filter Topology TopologicalSpace Homogenization

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem extendCube_of_mem {E : Type*} [Zero E] [TopologicalSpace E] (f : C(Metric.closedBall (0 : Vec d) (1 / 2), E))
    {y : Vec d} (hy : y ∈ Metric.closedBall (0 : Vec d) (1 / 2)) : extendCube f y = f ⟨y, hy⟩ :=
  by simp only [extendCube, hy, ↓reduceDIte]

/-- `extendCube` is 1-Lipschitz for the sup distance on `D̄`: uniform convergence of the traces on `D̄`
is uniform convergence of the extensions on `ℝ^d`. -/
private theorem tendstoUniformly_extendCube {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
    {F : ι → C(Metric.closedBall (0 : Vec d) (1 / 2), E)} {G : C(Metric.closedBall (0 : Vec d) (1 / 2), E)}
    (h : Tendsto F l (𝓝 G)) :
    TendstoUniformly (fun n ↦ extendCube (F n)) (extendCube G) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn y
  by_cases hy : y ∈ Metric.closedBall (0 : Vec d) (1 / 2)
  · rw [extendCube_of_mem _ hy, extendCube_of_mem _ hy]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) (by rwa [dist_comm] at hn)
  · simp only [extendCube, hy, ↓reduceDIte]
    simpa using hε

/-- The continuous linear map `a ↦ gradOfPartials a`. -/
private noncomputable def gradCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) :
    (Fin d → E) →L[ℝ] (Vec d →L[ℝ] E) :=
  ∑ l, (ContinuousLinearMap.smulRightL ℝ (Vec d) E (ContinuousLinearMap.proj l)).comp
    (ContinuousLinearMap.proj l)

private theorem gradCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : Fin d → E) :
    gradCLM E d a = gradOfPartials a := by
  simp [gradCLM, gradOfPartials]

/-- Closedness of the relation "`a` is the family of partial derivatives of `f` at every point of `D`". -/
private theorem isClosed_hasFDerivAt {Z E : Type*} [TopologicalSpace Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Z → C(Metric.closedBall (0 : Vec d) (1 / 2), E)}
    {a : Z → C(Metric.closedBall (0 : Vec d) (1 / 2), Fin d → E)} (hf : Continuous f)
    (ha : Continuous a) :
    IsClosed {z | ∀ (x : Vec d) (hx : x ∈ Metric.ball (0 : Vec d) (1 / 2)),
      HasFDerivAt (extendCube (f z))
        (gradOfPartials fun l ↦ a z ⟨x, Metric.ball_subset_closedBall hx⟩ l) x} := by
  set S := {z | ∀ (x : Vec d) (hx : x ∈ Metric.ball (0 : Vec d) (1 / 2)),
      HasFDerivAt (extendCube (f z))
        (gradOfPartials fun l ↦ a z ⟨x, Metric.ball_subset_closedBall hx⟩ l) x}
  refine isClosed_of_closure_subset fun z hz x hx ↦ ?_
  have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have h1 : Tendsto f (𝓝[S] z) (𝓝 (f z)) := (hf.tendsto z).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto a (𝓝[S] z) (𝓝 (a z)) := (ha.tendsto z).mono_left nhdsWithin_le_nhds
  have hu1 := tendstoUniformly_extendCube h1
  have hu2 : TendstoUniformly (fun (n : Z) y ↦ gradCLM E d (extendCube (a n) y))
      (fun y ↦ gradCLM E d (extendCube (a z) y)) (𝓝[S] z) :=
    (gradCLM E d).uniformContinuous.comp_tendstoUniformly (tendstoUniformly_extendCube h2)
  have hball : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball (0 : Vec d) (1 / 2) := Metric.isOpen_ball.mem_nhds hx
  have key := hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun n y ↦ extendCube (f n) y)
    (f' := fun n y ↦ gradCLM E d (extendCube (a n) y)) (l := 𝓝[S] z) (x := x)
    (hu2.tendstoUniformlyOnFilter.mono_right le_top) ?_ (Eventually.of_forall fun y ↦ hu1.tendsto_at y)
  · simpa [gradCLM_apply, extendCube_of_mem _ (Metric.ball_subset_closedBall hx)] using key
  · filter_upwards [(eventually_mem_nhdsWithin.prod_inl (𝓝 x)), hball.prod_inr (𝓝[S] z)]
      with n hn hn'
    have := hn n.2 hn'
    simpa [gradCLM_apply, extendCube_of_mem _ (Metric.ball_subset_closedBall hn')] using this

/-- The Banach space `𝓑` of `SkewC2` sits in `C2Triple d` as a closed subspace. -/
theorem isClosed_skewC2Submodule (d : ℕ) : IsClosed (skewC2Submodule d : Set (C2Triple d)) := by
  have hc (x : Metric.closedBall (0 : Vec d) (1 / 2)) (i k : Fin d) :
      Continuous fun b : C2Triple d ↦ b.1 x i k :=
    (continuous_apply k).comp ((continuous_apply i).comp ((continuous_eval_const x).comp continuous_fst))
  have h1 : IsClosed {b : C2Triple d | ∀ (x : Metric.closedBall (0 : Vec d) (1 / 2)) (i k : Fin d),
      b.1 x i k = -b.1 x k i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun i ↦ isClosed_iInter fun k ↦
      isClosed_eq (hc x i k) (hc x k i).neg
  have h2 := isClosed_hasFDerivAt (d := d) (f := fun b : C2Triple d ↦ b.1) (a := fun b ↦ b.2.1)
    continuous_fst (continuous_fst.comp continuous_snd)
  let Φ : C((Fin d → Fin d → Fin d → Fin d → ℝ), (Fin d → Fin d → Fin d → Fin d → ℝ)) :=
    ⟨fun v m l ↦ v l m, by fun_prop⟩
  have h3 := isClosed_hasFDerivAt (d := d) (f := fun b : C2Triple d ↦ b.2.1)
    (a := fun b ↦ Φ.comp b.2.2) (continuous_fst.comp continuous_snd)
    ((ContinuousMap.continuous_postcomp Φ).comp (continuous_snd.comp continuous_snd))
  convert h1.inter (h2.inter h3) using 1
  ext b
  constructor
  · rintro ⟨hs, hd⟩
    exact ⟨hs, fun x hx ↦ (hd x hx).1, fun x hx ↦ (hd x hx).2⟩
  · rintro ⟨hs, hd1, hd2⟩
    exact ⟨hs, fun x hx ↦ ⟨hd1 x hx, hd2 x hx⟩⟩

/-- `SkewC2 d` is complete: a closed subspace of the Banach space `C2Triple d`. -/
instance : CompleteSpace (SkewC2 d) := (isClosed_skewC2Submodule d).completeSpace_coe

/-- `SkewC2 d` is separable: `C2Triple d` is second countable. -/
instance : SeparableSpace (SkewC2 d) := inferInstance

end QuenchedIntermittency
