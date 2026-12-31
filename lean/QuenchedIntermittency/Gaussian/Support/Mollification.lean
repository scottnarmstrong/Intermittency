module

public import QuenchedIntermittency.Gaussian.Support.Covariance
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.CompactlySupported
import SpontaneousStochasticity.Gaussian.Field.ShellField

/-!
# Mollification in the shell support

A compactly supported shell and its first two derivatives are uniformly continuous and bounded.
Their translated jets can be integrated in the sup norm. Closedness of the Gaussian shell
support in the compact-open topology then gives the support assertion in Lemma 9.6, Step 2.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency.Separation
open scoped Matrix.Norms.Elementwise Convolution Pointwise

namespace QuenchedIntermittency.Gaussian

noncomputable section

variable {d : ℕ}

private abbrev ShellJet (d : ℕ) :=
  Mat d × (Vec d →L[ℝ] Mat d) × (Vec d →L[ℝ] Vec d →L[ℝ] Mat d)

-- Fix the two instances for continuous linear maps to the topology carried by the shell derivatives.
private theorem jetFirstContinuousSMul (d : ℕ) : ContinuousSMul ℝ (Vec d →L[ℝ] Mat d) :=
  @IsBoundedSMul.continuousSMul ℝ (Vec d →L[ℝ] Mat d) _ _ _ _ _
    (ShellField.instIsBoundedSMulDerivCarrier d)

local instance jetFirstComplete (d : ℕ) : CompleteSpace (Vec d →L[ℝ] Mat d) := by
  let _ : ContinuousSMul ℝ (Mat d) :=
    inferInstanceAs (ContinuousSMul ℝ (Fin d → Fin d → ℝ))
  let _ : CompleteSpace (Mat d) := inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))
  exact ContinuousLinearMap.instCompleteSpace

local instance jetSecondComplete (d : ℕ) : CompleteSpace (Vec d →L[ℝ] Vec d →L[ℝ] Mat d) :=
  @ContinuousLinearMap.instCompleteSpace ℝ ℝ _ _ (RingHom.id ℝ) (Vec d)
    (Vec d →L[ℝ] Mat d) _ _ _ _ _ inferInstance inferInstance inferInstance _ _
      (jetFirstContinuousSMul d) (jetFirstComplete d)

local instance jetContinuousSMul (d : ℕ) : ContinuousSMul ℝ (ShellJet d) :=
  IsBoundedSMul.continuousSMul

private theorem jetComplete (d : ℕ) : CompleteSpace (ShellJet d) := by
  let _ : CompleteSpace (Mat d) := inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))
  let _ : CompleteSpace (Vec d →L[ℝ] Mat d) := jetFirstComplete d
  let _ : CompleteSpace (Vec d →L[ℝ] Vec d →L[ℝ] Mat d) := jetSecondComplete d
  change CompleteSpace (Mat d × (Vec d →L[ℝ] Mat d) × (Vec d →L[ℝ] Vec d →L[ℝ] Mat d))
  infer_instance

private def shellJet (f : ShellField d) (x : Vec d) : ShellJet d :=
  (f x, f.deriv x, f.secondDeriv x)

private theorem continuous_shellJet (f : ShellField d) : Continuous (shellJet f) :=
  f.val.1.continuous.prodMk (f.deriv.continuous.prodMk f.secondDeriv.continuous)

private theorem hasCompactSupport_shellJet (f : ShellField d) (hf : HasCompactSupport f.val.1) :
    HasCompactSupport (shellJet f) := by
  refine HasCompactSupport.intro hf fun x hx ↦ ?_
  have hD : fderiv ℝ (⇑f.val.1) = f.deriv := funext fun y ↦ (f.hasFDerivAt y).fderiv
  have hDx : x ∉ tsupport f.deriv := fun h ↦ hx (tsupport_fderiv_subset ℝ (hD ▸ h))
  have h₂ : f.secondDeriv x = 0 :=
    (f.deriv_hasFDerivAt x).fderiv.symm.trans (fderiv_of_notMem_tsupport ℝ hDx)
  have h₀ : f x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h₁ : f.deriv x = 0 := image_eq_zero_of_notMem_tsupport hDx
  change (f x, f.deriv x, f.secondDeriv x) = 0
  rw [h₀, h₁, h₂]
  rfl

private def boundedTranslate {V E : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup E] (g : BoundedContinuousFunction V E) (t : V) : BoundedContinuousFunction V E :=
  g.compContinuous ⟨fun x ↦ x - t, continuous_id.sub continuous_const⟩

private theorem continuous_boundedTranslate {V E : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup E] {g : BoundedContinuousFunction V E} (hg : UniformContinuous g) :
    Continuous (boundedTranslate g) := by
  rw [Metric.uniformContinuous_iff] at hg
  refine Metric.continuous_iff.2 fun t ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun u hu ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (BoundedContinuousFunction.dist_le (half_pos hε).le).2
  intro x
  apply (h ?_).le
  change dist (x - u) (x - t) < δ
  rwa [dist_sub_left]

private def jetSupportSubmodule (M : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure) : Submodule ℝ (BoundedContinuousFunction (Vec d) (ShellJet d)) where
  carrier := {u | ∃ f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support, ∀ x, u x = shellJet f x}
  zero_mem' := ⟨ShellField.zero d, shellZero_zero_mem_support M hg, fun x ↦ by
    simp [shellJet]; rfl⟩
  add_mem' := by
    rintro u v ⟨f, hf, he⟩ ⟨g, hg', hg''⟩
    refine ⟨ShellField.add f g, shellZero_add_mem_support M hg hf hg', fun x ↦ ?_⟩
    change u x + v x = _
    rw [he, hg'']
    rfl
  smul_mem' := by
    rintro c u ⟨f, hf, he⟩
    refine ⟨ShellField.scale c f, shellZero_scale_mem_support M hg c hf, fun x ↦ ?_⟩
    change c • u x = _
    rw [he]
    simp [shellJet, ShellField.scale_apply, ShellField.scale_deriv, ShellField.scale_secondDeriv]; rfl

private def forgetBoundedJet (u : BoundedContinuousFunction (Vec d) (ShellJet d)) : ShellAmbient d :=
  (⟨fun x ↦ (u x).1, u.continuous.fst⟩,
    ⟨fun x ↦ (u x).2.1, u.continuous.snd.fst⟩,
    ⟨fun x ↦ (u x).2.2, u.continuous.snd.snd⟩)

private theorem continuous_forgetBoundedJet : Continuous (forgetBoundedJet (d := d)) := by
  have h : Continuous fun p : (BoundedContinuousFunction (Vec d) (ShellJet d)) × Vec d ↦ p.1 p.2 :=
    continuous_fst.eval continuous_snd
  exact (ContinuousMap.continuous_of_continuous_uncurry _ h.fst).prodMk
    ((ContinuousMap.continuous_of_continuous_uncurry _ h.snd.fst).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ h.snd.snd))

private theorem integral_mem_shellJet_submodule {V E : Type*} [TopologicalSpace V] [T2Space V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V} [IsLocallyFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : Submodule ℝ E) (hT : IsClosed (T : Set E)) {A : V → E} (hA : Continuous A)
    (hAc : HasCompactSupport A) (hAT : ∀ y, A y ∈ T) : (∫ y, A y ∂μ) ∈ T := by
  let B (y : V) : T := ⟨A y, hAT y⟩
  have hc : Continuous B := hA.subtype_mk _
  have hs : HasCompactSupport B := hAc.mono fun y hy ↦ fun H ↦ hy (Subtype.ext H)
  have := hT.completeSpace_coe
  rw [show (∫ y, A y ∂μ) = T.subtypeL (∫ y, B y ∂μ) from
    T.subtypeL.integral_comp_comm (hc.integrable_of_hasCompactSupport hs)]
  exact (∫ y, B y ∂μ).property

private theorem integral_boundedTranslate {V E : Type*}
    [NormedAddCommGroup V] [MeasureSpace V] [BorelSpace V]
    [IsLocallyFiniteMeasure (volume : Measure V)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [hE : CompleteSpace E]
    (T : Submodule ℝ (BoundedContinuousFunction V E))
    {ρ : V → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (g : BoundedContinuousFunction V E) (hg : UniformContinuous g)
    (hT : ∀ y, boundedTranslate g y ∈ T) :
    ∃ u ∈ closure (T : Set (BoundedContinuousFunction V E)),
      ∀ x : V, u x = ∫ y, ρ y • g (x - y) := by
  let A (y : V) := ρ y • boundedTranslate g y
  have hA : Continuous A := hρ.smul (continuous_boundedTranslate hg)
  have hAc : HasCompactSupport A := hρc.smul_right (f' := boundedTranslate g)
  have hJ : (∫ y, A y) ∈ T.topologicalClosure :=
    integral_mem_shellJet_submodule T.topologicalClosure T.isClosed_topologicalClosure hA hAc
      (fun y ↦ T.le_topologicalClosure (T.smul_mem _ (hT y)))
  refine ⟨∫ y, A y, hJ, fun x ↦ ?_⟩
  let L : BoundedContinuousFunction V E →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ x
  exact (L.integral_comp_comm (hA.integrable_of_hasCompactSupport hAc)).symm

private theorem exists_bounded_jet_integral (M : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure) (ρ : Vec d → ℝ)
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (f : ShellField d) (hf : f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support)
    (hfc : HasCompactSupport f.val.1) :
    ∃ u ∈ closure (jetSupportSubmodule M hg : Set (BoundedContinuousFunction (Vec d) (ShellJet d))),
      ∀ x : Vec d, u x = ∫ y, ρ y • shellJet f (x - y) := by
  let g := (⟨⟨shellJet f, continuous_shellJet f⟩, hasCompactSupport_shellJet f hfc⟩ :
    CompactlySupportedContinuousMap (Vec d) (ShellJet d)).toBoundedContinuousFunction
  have hgU : UniformContinuous g :=
    (hasCompactSupport_shellJet f hfc).uniformContinuous_of_continuous (continuous_shellJet f)
  refine integral_boundedTranslate (hE := jetComplete d) (jetSupportSubmodule M hg)
    hρ hρc g hgU fun y ↦ ?_
  exact ⟨ShellField.translate (-y) f, shellZero_translate_mem_support M _ hf, fun x ↦ by
    change shellJet f (x - y) = shellJet (ShellField.translate (-y) f) x
    simp only [shellJet, sub_eq_add_neg, ShellField.translate_apply, ShellField.translate_deriv,
      ShellField.translate_secondDeriv]⟩

private theorem forgetBoundedJet_eq {u : BoundedContinuousFunction (Vec d) (ShellJet d)}
    {s : ShellField d} (e : ∀ x, u x = shellJet s x) : forgetBoundedJet u = s.val :=
  Prod.ext (ContinuousMap.ext fun x ↦ congrArg Prod.fst (e x))
    (Prod.ext (ContinuousMap.ext fun x ↦ congrArg (Prod.fst ∘ Prod.snd) (e x))
      (ContinuousMap.ext fun x ↦ congrArg (Prod.snd ∘ Prod.snd) (e x)))

private theorem shell_mem_support_of_jet_integral (M : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure) (ρ : Vec d → ℝ)
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (f : ShellField d) (hf : f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support)
    (hfc : HasCompactSupport f.val.1) {s : ShellField d}
    (hs : ∀ x, shellJet s x = ∫ y, ρ y • shellJet f (x - y)) :
    s ∈ (ShellField.zeroShellLaw M.P).toMeasure.support := by
  obtain ⟨u, hu, he⟩ := exists_bounded_jet_integral M hg ρ hρ hρc f hf hfc
  let S := (ShellField.zeroShellLaw M.P).toMeasure.support
  let T := jetSupportSubmodule M hg
  have himage : forgetBoundedJet '' (T : Set (BoundedContinuousFunction (Vec d) (ShellJet d))) ⊆
      Subtype.val '' S := by
    rintro _ ⟨w, ⟨v, hv, hvw⟩, rfl⟩
    exact ⟨v, hv, (forgetBoundedJet_eq hvw).symm⟩
  have hc : s.val ∈ closure (Subtype.val '' S) := by
    rw [← forgetBoundedJet_eq (fun x ↦ (he x).trans (hs x).symm)]
    refine closure_mono himage ?_
    exact closure_subset_preimage_closure_image continuous_forgetBoundedJet hu
  exact (Measure.isClosed_support (μ := (ShellField.zeroShellLaw M.P).toMeasure)).closure_eq ▸
    (IsEmbedding.subtypeVal.closure_eq_preimage_closure_image S).symm ▸ hc

theorem fderiv_scalar_convolution {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasureSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsLocallyFiniteMeasure (volume : Measure V)] [(volume : Measure V).IsAddLeftInvariant]
    {ρ : V → ℝ} (hρ : LocallyIntegrable ρ) {g : V → E}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) (x : V) :
    fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) x =
      ∫ y, ρ y • fderiv ℝ g (x - y) := by
  exact (hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hρ hg x).fderiv

private theorem shell_convolution_skew (f : ShellField d) {ρ : Vec d → ℝ}
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (x : Vec d) (i j : Fin d) :
    (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f.val.1) x i j =
      -(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f.val.1) x j i := by
  let L : ℝ →L[ℝ] Mat d →L[ℝ] Mat d := ContinuousLinearMap.lsmul ℝ ℝ
  let A (i j : Fin d) : Mat d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Mat d →L[ℝ] (Fin d → ℝ))
  have hc : Continuous (fun y : Vec d ↦ L (ρ y) (f (x - y))) :=
    hρ.smul (f.val.1.continuous.comp (continuous_const.sub continuous_id))
  have hi := hc.integrable_of_hasCompactSupport (μ := (volume : Measure (Vec d)))
    (hρc.smul_right (f' := fun y ↦ f (x - y)))
  have he (p q : Fin d) : A p q (∫ y, L (ρ y) (f (x - y))) =
      ∫ y, A p q (L (ρ y) (f (x - y))) := ((A p q).integral_comp_comm hi).symm
  calc
    _ = ∫ y, A i j (L (ρ y) (f (x - y))) := he i j
    _ = -(∫ y, A j i (L (ρ y) (f (x - y)))) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      change ρ y * f (x - y) i j = -(ρ y * f (x - y) j i)
      rw [f.skew_entry (x - y) i j, mul_neg]
    _ = _ := congrArg Neg.neg ((he j i).symm)

private theorem jet_integral_projection {V E F : Type*} [MeasurableSpace V]
    {μ : Measure V} [NormedAddCommGroup E] [NormedSpace ℝ E] [hE : CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [hF : CompleteSpace F]
    (L : E →L[ℝ] F) {A : V → E} (hA : Integrable A μ) :
    L (∫ y, A y ∂μ) = ∫ y, L (A y) ∂μ := (L.integral_comp_comm hA).symm

private theorem shellJet_integral_eq (f s : ShellField d) {ρ : Vec d → ℝ}
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hval : ∀ x, s x = ∫ y, ρ y • f (x - y))
    (hs₁ : ∀ x, s.deriv x = ∫ y, ρ y • f.deriv (x - y))
    (hs₂ : ∀ x, s.secondDeriv x = ∫ y, ρ y • f.secondDeriv (x - y))
    (x : Vec d) : shellJet s x = ∫ y, ρ y • shellJet f (x - y) := by
  have hc : Continuous (fun y : Vec d ↦ ρ y • shellJet f (x - y)) :=
    hρ.smul ((continuous_shellJet f).comp (continuous_const.sub continuous_id))
  have hi := hc.integrable_of_hasCompactSupport (μ := (volume : Measure (Vec d)))
    (hρc.smul_right (f' := fun y ↦ shellJet f (x - y)))
  let A : ShellJet d →L[ℝ] Mat d := ContinuousLinearMap.fst ℝ _ _
  let B : ShellJet d →L[ℝ] (Vec d →L[ℝ] Mat d) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let D : ShellJet d →L[ℝ] (Vec d →L[ℝ] Vec d →L[ℝ] Mat d) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change s x = A (∫ y, ρ y • shellJet f (x - y))
    exact (hval x).trans (jet_integral_projection (hE := jetComplete d)
      (hF := inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))) A hi).symm
  · change s.deriv x = B (∫ y, ρ y • shellJet f (x - y))
    exact (hs₁ x).trans (jet_integral_projection (hE := jetComplete d)
      (hF := jetFirstComplete d) B hi).symm
  · change s.secondDeriv x = D (∫ y, ρ y • shellJet f (x - y))
    exact (hs₂ x).trans (jet_integral_projection (hE := jetComplete d)
      (hF := jetSecondComplete d) D hi).symm

public section

/-- Mollification by a smooth compactly supported scalar kernel sends a compactly supported
shell in the Gaussian support to a smooth compactly supported shell in the same support. -/
theorem exists_shellZero_mollification (M : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure)
    (f : ShellField d) (hf : f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support)
    (hfc : HasCompactSupport f.val.1) (ρ : Vec d → ℝ)
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρc : HasCompactSupport ρ) :
    ∃ s : ShellField d, s ∈ (ShellField.zeroShellLaw M.P).toMeasure.support ∧
      ContDiff ℝ (⊤ : ℕ∞) s.val.1 ∧ HasCompactSupport s.val.1 ∧
      (∀ x, s x = ∫ y, ρ y • f (x - y)) ∧
      ∀ x, s.deriv x = ∫ y, ρ y • f.deriv (x - y) := by
  let L : ℝ →L[ℝ] Mat d →L[ℝ] Mat d := ContinuousLinearMap.lsmul ℝ ℝ
  let F : Vec d → Mat d := ρ ⋆[L] f.val.1
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    hρc.contDiff_convolution_left L hρ f.val.1.continuous.locallyIntegrable
  have hFc : HasCompactSupport F := by
    have hk : IsCompact (tsupport ρ + tsupport (⇑f.val.1)) := hρc.isCompact.add hfc.isCompact
    refine HasCompactSupport.of_support_subset_isCompact hk ?_
    exact (support_convolution_subset L).trans (add_subset_add subset_closure subset_closure)
  have hskew := shell_convolution_skew f hρ.continuous hρc
  let s := SpontaneousStochasticity.Gaussian.shellFieldOfContDiff F
    (hF.of_le (by simp)) hskew
  have hval : ⇑s.val.1 = F := funext fun x ↦
    SpontaneousStochasticity.Gaussian.shellFieldOfContDiff_apply _ _ x
  have hfD : fderiv ℝ (⇑f.val.1) = f.deriv := funext fun x ↦ (f.hasFDerivAt x).fderiv
  have hfD' : fderiv ℝ (⇑f.deriv) = f.secondDeriv :=
    funext fun x ↦ (f.deriv_hasFDerivAt x).fderiv
  have hcD : HasCompactSupport f.deriv := hfD ▸ hfc.fderiv ℝ
  have hfd : ContDiff ℝ 1 (⇑f.deriv) := hfD ▸ f.contDiff_two.fderiv_right (by norm_num)
  have hr := hρ.continuous.locallyIntegrable (μ := (volume : Measure (Vec d)))
  have hD (x : Vec d) : fderiv ℝ F x = ∫ y, ρ y • f.deriv (x - y) := by
    rw [← hfD]
    exact fderiv_scalar_convolution hr hfc (f.contDiff_two.of_le (by norm_num)) x
  have hD' : fderiv ℝ F = ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (⇑f.deriv) := funext hD
  have hs₁ (x : Vec d) : s.deriv x = ∫ y, ρ y • f.deriv (x - y) :=
    (SpontaneousStochasticity.Gaussian.shellFieldOfContDiff_deriv _ _ x).trans (hD x)
  have hs₂ (x : Vec d) : s.secondDeriv x = ∫ y, ρ y • f.secondDeriv (x - y) := by
    rw [show s.secondDeriv x = fderiv ℝ (fderiv ℝ F) x from
      SpontaneousStochasticity.Gaussian.shellFieldOfContDiff_secondDeriv _ _ x, hD', ← hfD']
    exact fderiv_scalar_convolution hr hcD hfd x
  have hjet := shellJet_integral_eq f s hρ.continuous hρc (congrFun hval) hs₁ hs₂
  exact ⟨s, shell_mem_support_of_jet_integral M hg ρ hρ.continuous hρc f hf hfc hjet,
    hval.symm ▸ hF, hval.symm ▸ hFc, congrFun hval, hs₁⟩

end

end

end QuenchedIntermittency.Gaussian
