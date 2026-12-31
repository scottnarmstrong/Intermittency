module
public import QuenchedIntermittencyChallenges.Bridge.SharedDefs
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN

/-! # Property (AN) and the Gaussian component -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section

namespace Bridge

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)

variable {d : ℕ} {P : Measure (Env d)} {γ cstar ν : ℝ}

open QuenchedIntermittency (SkewC2 skewC2Submodule extendCube gradOfPartials
  restrictShell topShellSum)

private theorem extendCube_eq {E : Type*} [Zero E] (f : UnitCube d → E) :
    extendCube f = Function.extend Subtype.val f 0 := by
  funext x
  by_cases hx : x ∈ UnitCube d
  · simpa only [extendCube, dite_eq_left hx] using
      (Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩).symm
  · have hx' : ¬∃ y : UnitCube d, y.1 = x := by
      rintro ⟨y, rfl⟩
      exact hx y.property
    rw [extendCube, dite_eq_right hx, Function.extend_apply' f (0 : Vec d → E) x hx']
    rfl

private theorem skewC2_mem_iff (b : C2Triple d) :
    b ∈ skewC2Submodule d ↔ IsSkewC2 b := by
  change QuenchedIntermittency.IsSkewC2 b ↔ IsSkewC2 b
  simp only [QuenchedIntermittency.IsSkewC2, IsSkewC2, extendCube_eq, gradOfPartials]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h x hx
    exact h x.1 hx
  · intro h x hx
    exact h ⟨x, Metric.ball_subset_closedBall hx⟩ hx

private theorem eq_of_eq_on_openCube {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : C(UnitCube d, E)}
    (h : ∀ x : UnitCube d, x.1 ∈ Metric.ball (0 : Vec d) (1 / 2) → f x = g x) :
    f = g := by
  ext x
  apply (Set.EqOn.closure (s := {x : UnitCube d | x.1 ∈ Metric.ball (0 : Vec d) (1 / 2)})
    h f.continuous g.continuous)
  rw [closure_subtype]
  have himage : Subtype.val '' {x : UnitCube d | x.1 ∈ Metric.ball (0 : Vec d) (1 / 2)} =
      Metric.ball (0 : Vec d) (1 / 2) := by
    ext y
    exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx,
      fun hy ↦ ⟨⟨y, Metric.ball_subset_closedBall hy⟩, hy, rfl⟩⟩
  rw [himage, closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  exact x.property

private theorem gradOfPartials_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin d → E) (i : Fin d) : gradOfPartials a (Pi.single i 1) = a i := by
  simp only [gradOfPartials, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

-- The value determines both derivative arrays on the open cube, then on its closure.
private theorem skewC2_eq_of_values {a b : SkewC2 d}
    (h : (a : C2Triple d).1 = (b : C2Triple d).1) : a = b := by
  have ha := a.property.2
  have hb := b.property.2
  have h₁ : a.val.2.1 = b.val.2.1 := by
    apply eq_of_eq_on_openCube
    intro x hx
    have hda := (ha x.1 hx).1
    rw [h] at hda
    have hD := hda.unique (hb x.1 hx).1
    funext i
    simpa only [gradOfPartials_single] using
      congrArg (fun D : Vec d →L[ℝ] (Fin d → Fin d → ℝ) ↦ D (Pi.single i 1)) hD
  have h₂ : a.val.2.2 = b.val.2.2 := by
    apply eq_of_eq_on_openCube
    intro x hx
    have hda := (ha x.1 hx).2
    rw [h₁] at hda
    have hD := hda.unique (hb x.1 hx).2
    funext i j
    have hj := congrArg (fun D : Vec d →L[ℝ] (Fin d → Fin d → Fin d → ℝ) ↦ D (Pi.single j 1)) hD
    simpa only [gradOfPartials_single] using congrFun hj i
  exact Subtype.ext (Prod.ext h (Prod.ext h₁ h₂))

private theorem topShellSum_entry (L : ℕ) (ω : Env d) (x : UnitCube d) (i k : Fin d) :
    (topShellSum L (envEquiv ω)).val.1 x i k = ∑ n ∈ Finset.range L, ω (-n) x.1 i k := by
  simp only [topShellSum, Submodule.coe_sum, Prod.fst_sum, ContinuousMap.sum_apply,
    Finset.sum_apply]
  rfl

private theorem analytic_comp {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : IsRealAnalytic f)
    (e : B →L[ℝ] E) : IsRealAnalytic (f ∘ e) := by
  intro b₀
  obtain ⟨U, hU, p, hp⟩ := hf (e b₀)
  refine ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds hU,
    fun k ↦ (p k).compContinuousLinearMap (fun _ ↦ e), ?_⟩
  intro b hb
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_sub, Function.comp_apply]
    using hp (e b) hb

section
-- The compact law uses the product σ-algebra on raw fields.
local instance : MeasurableSpace (Vec d → Mat d) := MeasurableSpace.pi

private theorem map_env_eq_of_map_values_eq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {s : A → Env d} (hs : Measurable s)
    (h : P.map (fun ω k ↦ (ω k).1) = μ.map (fun a k ↦ (s a k).1)) :
    P = μ.map s := by
  let V : Env d → ℤ → Vec d → Mat d := fun ω k ↦ (ω k).1
  have hV : Measurable V :=
    Measurable.of_eval fun k ↦ measurable_shell_val.comp (measurable_pi_apply k)
  have hle : (MeasurableSpace.pi : MeasurableSpace (Env d)) ≤
      MeasurableSpace.comap V MeasurableSpace.pi := by
    refine iSup_le fun k ↦ ?_
    rw [instMeasurableSpaceShell, MeasurableSpace.comap_comp]
    exact Measurable.comap_le ((measurable_pi_apply (X := fun _ : ℤ ↦ Vec d → Mat d) k).comp
      (comap_measurable V))
  ext t ht
  obtain ⟨u, hu, rfl⟩ := hle t ht
  have he : P.map V u = μ.map (V ∘ s) u := DFunLike.congr_fun h u
  rw [Measure.map_apply hV hu, Measure.map_apply (hV.comp hs) hu] at he
  rwa [Measure.map_apply hs (hV hu)]

end

private def addShell (a b : Shell d) : Shell d :=
  ⟨a.1 + b.1, a.contDiff.add b.contDiff, fun x ↦ by
    change (a x + b x)ᵀ = -(a x + b x)
    rw [Matrix.transpose_add, a.skew, b.skew, neg_add]⟩

private theorem measurable_addEnv : Measurable
    (fun q : Env d × Env d ↦ fun k ↦ addShell (q.1 k) (q.2 k)) := by
  apply Measurable.of_eval
  intro k
  apply measurable_to_shell
  intro x
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have ev : Measurable (fun a : Env d ↦ a k x i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_shell_eval x).comp (measurable_pi_apply k)))
  exact (ev.comp measurable_fst).add (ev.comp measurable_snd)

section
variable (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
  (hP : IsShellModel P γ cstar)

theorem hasPropertyAN_iff : HasPropertyAN P ↔
    QuenchedIntermittency.HasPropertyAN (toModel hd hγ hc hν hP) := by
  let ι := (skewC2Submodule d).subtypeₗᵢ
  have hι : Set.range ι = {b | IsSkewC2 b} := by
    ext b
    exact ⟨fun ⟨a, ha⟩ ↦ (skewC2_mem_iff b).1 (ha ▸ a.property),
      fun hb ↦ ⟨⟨b, (skewC2_mem_iff b).2 hb⟩, rfl⟩⟩
  have ae_iff {p : (ℤ → ShellField d) → Prop} :
      (∀ᵐ ω ∂(toModel hd hγ hc hν hP).P.toMeasure, p ω) ↔
        ∀ᵐ ω ∂P, p (envEquiv ω) := by
    change (∀ᵐ ω ∂P.map envEquiv, p ω) ↔ _
    rw [← envEquiv.map_ae]
    exact Filter.eventually_map
  constructor
  · intro h L hL f hf hf₀
    let h' := @h (SkewC2 d) inferInstance inferInstance
    have hae : ∀ᵐ ω ∂P, f (topShellSum L (envEquiv ω)) ≠ 0 := by
      filter_upwards [h' ι hι L hL f hf hf₀] with ω hω
      exact hω (topShellSum L (envEquiv ω)) (topShellSum_entry L ω)
    have hlib := (ae_iff (p := fun ω ↦ f (topShellSum L ω) ≠ 0)).2 hae
    simpa only [not_not] using MeasureTheory.ae_iff.1 hlib
  · intro h B _ _ j hj L hL f hf hf₀
    have hjmem (b : B) : j b ∈ skewC2Submodule d := by
      apply (skewC2_mem_iff _).2
      have hb : j b ∈ Set.range j := Set.mem_range_self b
      rwa [hj] at hb
    let j' : B →ₗᵢ[ℝ] SkewC2 d := ⟨j.toLinearMap.codRestrict _ hjmem, j.norm_map⟩
    have hsurj : Function.Surjective j' := by
      intro b
      have hb : (b : C2Triple d) ∈ Set.range j := by
        rw [hj]
        exact (skewC2_mem_iff _).1 b.property
      obtain ⟨a, ha⟩ := hb
      exact ⟨a, Subtype.ext ha⟩
    let e : B ≃ₗᵢ[ℝ] SkewC2 d := LinearIsometryEquiv.ofSurjective j' hsurj
    have hzero : (f ∘ e.symm) 0 ≠ 0 := by
      change f (e.symm 0) ≠ 0
      rw [e.symm.map_zero]
      exact hf₀
    have hf' : IsRealAnalytic (f ∘ e.symm) :=
      analytic_comp (B := SkewC2 d) hf e.symm.toLinearIsometry.toContinuousLinearMap
    have he := h L hL (f ∘ e.symm) hf' hzero
    have hae : ∀ᵐ ω ∂P, f (e.symm (topShellSum L (envEquiv ω))) ≠ 0 :=
      (ae_iff (p := fun ω ↦ f (e.symm (topShellSum L ω)) ≠ 0)).1
        (MeasureTheory.ae_iff.2 (by simpa only [not_not, Function.comp_apply] using he))
    filter_upwards [hae] with ω hω b hb
    have heq : e b = topShellSum L (envEquiv ω) := by
      apply skewC2_eq_of_values
      ext x i k
      exact (hb x i k).trans (topShellSum_entry L ω x i k).symm
    rwa [← heq, e.symm_apply_apply] at hω

theorem hasGaussianComponent (cG : ℝ) (hG : 0 < cG) (h : HasGaussianComponent P γ cG) :
    QuenchedIntermittency.HasGaussianComponent (toModel hd hγ hc hν hP) γ cG := by
  obtain ⟨Pg, Pr, hPg, hR, hPr, hGauss, hlaw⟩ := h
  let : IsProbabilityMeasure Pg := hPg.isProbabilityMeasure
  let : IsProbabilityMeasure Pr := hPr
  let s : Env d × Env d → Env d := fun q k ↦ addShell (q.1 k) (q.2 k)
  have hs : Measurable s := measurable_addEnv
  have hsum : P = (Pg.prod Pr).map s := map_env_eq_of_map_values_eq hs hlaw
  let g : Env d × Env d → ℤ → ShellField d := envEquiv ∘ Prod.fst
  let r : Env d × Env d → ℤ → ShellField d := envEquiv ∘ Prod.snd
  have hg : Measurable g := envEquiv.measurable.comp measurable_fst
  have hgm : (Pg.prod Pr).map g = Pg.map envEquiv := by
    rw [show g = envEquiv ∘ Prod.fst from rfl, ← Measure.map_map envEquiv.measurable
      measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨Env d × Env d, inferInstance, Pg.prod Pr, inferInstance,
    envEquiv ∘ s, g, r, envEquiv.measurable.comp hs, hg, envEquiv.measurable.comp measurable_snd,
    ?_, fun _ _ _ ↦ rfl, indepFun_prod envEquiv.measurable envEquiv.measurable, ?_,
    toModel hd hγ hG hν hPg, hgm.symm, isShellModel_toModel hd hγ hG hν hPg,
    isRotationInvariant_toModel hd hγ hG hν hPg hR⟩
  · exact (Measure.map_map envEquiv.measurable hs).symm.trans (congrArg (Measure.map envEquiv) hsum.symm)
  · let X (t : ℤ × Vec d × Fin d × Fin d) (ω : Env d) :=
      ω t.1 t.2.1 t.2.2.1 t.2.2.2
    have hX (t : ℤ × Vec d × Fin d × Fin d) : Measurable (X t) :=
      (measurable_pi_apply t.2.2.2).comp ((measurable_pi_apply t.2.2.1).comp
        ((measurable_shell_eval t.2.1).comp (measurable_pi_apply t.1)))
    have hm : (Pg.prod Pr).map Prod.fst = Pg := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    change QuenchedIntermittency.IsCentredGaussianProcess (fun t ↦ X t ∘ Prod.fst) (Pg.prod Pr)
    refine ⟨⟨fun I ↦ ?_⟩, fun t ↦ ?_⟩
    · have hI : Measurable (fun ω : Env d ↦ I.restrict (X · ω)) :=
        Measurable.of_eval fun t ↦ hX t
      change HasGaussianLaw ((fun ω : Env d ↦ I.restrict (X · ω)) ∘ Prod.fst) (Pg.prod Pr)
      refine ⟨(hI.comp measurable_fst).aemeasurable, ?_⟩
      rw [← Measure.map_map hI measurable_fst, hm]
      exact (hGauss.1.hasGaussianLaw I).isGaussian_map
    · change ∫ q : Env d × Env d, X t q.1 ∂Pg.prod Pr = 0
      have hXm : AEStronglyMeasurable (X t) ((Pg.prod Pr).map Prod.fst) :=
        (hX t).aestronglyMeasurable
      rw [← integral_map measurable_fst.aemeasurable hXm, hm]
      exact hGauss.2 t

end

end Bridge

end
end IntermittencyChallenge
end
