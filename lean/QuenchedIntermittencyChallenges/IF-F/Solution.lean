module
public import QuenchedIntermittencyChallenges.«IF-F».Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.Cells
public import QuenchedIntermittencyChallenges.Bridge.Response
import IntermittentField.Frozen.secondVariation_rate
import IntermittentField.Frozen.tendsto_secondVariation
import IntermittentField.Frozen.tendsto_composition_signedDerivative
import IntermittentField.Frozen.coefficient_difference
import IntermittentField.Frozen.markedMoment_witness
import IntermittentField.Frozen.exists_markedMoment_ne
import IntermittentField.Frozen.tendsto_markedMoment_gradMatrix
import IntermittentField.Frozen.tendsto_markedMoment_composition
import IntermittentField.Frozen.not_separableChaos
import IntermittentField.Frozen.existsUnique_isShellResponseC1
import IntermittentField.Frozen.isShellResponseC1_shellResponseC1
import IntermittentField.Frozen.existsUnique_isInviscidLimit
import IntermittentField.Frozen.integral_inviscidCellMatrix
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Frozen.variance_triadic_lower_bound
import QuenchedIntermittencyChallenges.«IF-F».Lemmas
import IntermittentField.Second.Dirichlet.Shell
import IntermittentField.Second.Pathwise.Skew
import IntermittentField.Second.MarkB.Marks

/-! # Solution of the Challenge on *The intermittent field*, Theorem 3.11 -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise Pointwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

/-- Isotropic models satisfying Definition 2.1 exist for sufficiently small positive `cstar`.
The shell assumptions are Assumptions 2.1 and 2.2 of [AZ]. -/
theorem exists_isShellModel (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∃ P : MeasureTheory.Measure (Env d), IsShellModel P γ cstar ∧ IsRotationInvariant P := by
  exact Bridge.exists_isShellModel d hd

/-- At sufficiently small positive `cstar`, the same zero-shell law is realized by isotropic
models at every `γ ∈ (0, 1/4]`. -/
theorem exists_fixed_law (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∃ μ₀ : Measure (Shell d), ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → ∃ P : Measure (Env d),
        IsShellModel P γ cstar ∧ IsRotationInvariant P ∧ P.map (fun ω ↦ ω 0) = μ₀ := by
  exact exists_fixed_law_aux d hd

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- The series `∑_{k ≤ m} 𝐣_k(x)` converges, almost surely for all `m` and `x`. -/
theorem ae_summable_shells (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (x : Vec d), Summable fun r : ℕ ↦ ω (m - r) x := by
  exact Bridge.ae_summable hd hγ hcstar hP

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- Almost surely, for every `ν > 0` and `m`, the Dirichlet problem for `𝐚_m` in a bounded open set
has a solution `(u, ∇u)`, unique up to null sets. -/
theorem solution_wellPosed (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (ν : ℝ) (m : ℤ) (U : Set (Vec d)) (ξ : Vec d), 0 < ν →
      IsOpen U → Bornology.IsBounded U → U.Nonempty →
      IsSolution U (coeffField ν m ω) ξ (solution U (coeffField ν m ω) ξ) ∧
      ∀ s, IsSolution U (coeffField ν m ω) ξ s →
        s.1 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).1 ∧
        s.2 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).2 := by
  exact Bridge.dirichlet_wellPosed hd hγ hcstar hP


open Bridge SecondOrder
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)
open Homogenization (H10Function hilbertVectorL2ToVectorL2)
open DivergenceFormProcess.Form (ZeroTraceSobolev)

private theorem responseC1_eq [NeZero d] {J : Vec d → Mat d} (hJ : ContDiff ℝ 2 J) (e : Vec d) :
    responseC1 (fun x ↦ J x *ᵥ e) = IntermittentField.shellResponseC1 (fun x ↦ J x *ᵥ e) := by
  let F : Vec d → Vec d := fun x ↦ J x *ᵥ e
  have hF : MemLp F 2 (volume.restrict (AnomalousScaling.cube (0 : Vec d) 0)) :=
    IntermittentField.sodir_memLp_of_continuous (by fun_prop)
  have he := IntermittentField.existsUnique_isShellResponseC1 J hJ e
  have hl := IntermittentField.isShellResponseC1_shellResponseC1 he.exists
  have hc : IsC1Response F (responseC1 F) :=
    Classical.epsilon_spec ⟨_, (isC1Response_iff F hF _).2 hl⟩
  exact (he.unique ((isC1Response_iff F hF _).1 hc) hl)

private theorem shellPotential_eq [NeZero d] {J : Vec d → Mat d} (hJ : ContDiff ℝ 2 J) :
    shellPotential J = IntermittentField.shellPotential J := by
  funext x a
  exact congrFun (responseC1_eq hJ (Pi.single a 1)) x

private theorem compositionPotential_eq [NeZero d] {J₀ J₁ : Vec d → Mat d}
    (hJ₀ : ContDiff ℝ 2 J₀) (hJ₁ : ContDiff ℝ 2 J₁) (e : Vec d) :
    compositionPotential J₀ J₁ e = IntermittentField.compositionPotential J₀ J₁ e := by
  funext x
  unfold compositionPotential IntermittentField.compositionPotential

  rw [shellPotential_eq hJ₁]
  unfold grad
  rw [show Classical.epsilon (IsC1Response fun y ↦ J₀ y *ᵥ e) = _ from responseC1_eq hJ₀ e]
  rfl

private theorem unitShell_eq (γ : ℝ) (m : ℤ) (k : ℕ) (ω : Env d) :
    unitShell γ m k ω = IntermittentField.unitShell γ m k (envEquiv ω) := rfl

private theorem scaledShell_smooth (γ : ℝ) (m : ℤ) (k : ℕ) (ω : Env d) :
    ContDiff ℝ 2 (fun x ↦ unitShell γ m k ω ((3 : ℝ) ^ k • x)) := by
  rw [unitShell_eq]
  exact IntermittentField.sodir_unitShell_contDiff γ m k (envEquiv ω)

private theorem model_marginal {P : Measure (Env d)} {γ cstar ν : ℝ}
    (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) {μ : Measure (Shell d)} (hμ : P.map (fun ω ↦ ω 0) = μ) :
    (toModel hd hγ hc hν hP).P.toMeasure.map (fun ω ↦ ω 0) = μ.map shellEquiv := by
  change (P.map envEquiv).map (fun ω : ℤ → ShellField d ↦ ω 0) = _
  rw [← hμ]
  have h₀ : Measurable (fun ω : Env d ↦ ω 0) := measurable_pi_apply 0
  have h₁ : Measurable (fun ω : ℤ → ShellField d ↦ ω 0) := measurable_pi_apply 0
  exact (Measure.map_map h₁ envEquiv.measurable).trans
    (Measure.map_map shellEquiv.measurable h₀).symm

@[simp] private theorem prod_env_apply {Ω : Type*} [MeasurableSpace Ω] (q : Env d × Ω) :
    (envEquiv.prodCongr (MeasurableEquiv.refl Ω)) q = (envEquiv q.1, q.2) := rfl

private theorem prod_env_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure (Env d))
    (Q : Measure Ω) [SFinite P] [SFinite Q] :
    (P.map envEquiv).prod Q = (P.prod Q).map (envEquiv.prodCongr (MeasurableEquiv.refl Ω)) := by
  have he : Prod.map (envEquiv (d := d)) (id : Ω → Ω) =
      envEquiv.prodCongr (MeasurableEquiv.refl Ω) := by
    funext q
    rfl
  simpa only [Measure.map_id, he] using Measure.map_prod_map P Q envEquiv.measurable (measurable_id (α := Ω))

private theorem singleShellMap_lib [NeZero d] {Ω : Type} [MeasurableSpace Ω]
    {P : ℕ → Measure (Env d)} {γ m k c}
    {M : ℕ → ABKModel d} (hM : ∀ N, (M N).P.toMeasure = (P N).map envEquiv)
    (hP : ∀ N, IsProbabilityMeasure (P N)) (Q : Measure Ω) [IsProbabilityMeasure Q]
    {Φ : ℕ → Bool → Env d → Ω → Vec d → Vec d} (h : IsSingleShellMap P γ m k c Q Φ) :
    IntermittentField.IsSingleShellMap M γ m k c Q
      (fun N b ω ↦ Φ N b (envEquiv.symm ω)) := by
  obtain ⟨hc, hmeas, hmap, hsmooth, hlim⟩ := h
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · intro N b
    exact (hmeas N b).comp (((envEquiv.symm.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  · simpa only [← cube_eq] using fun N b ω ↦ hmap N b (envEquiv.symm ω)
  · simpa only [← cube_eq] using fun N b ω ↦ hsmooth N b (envEquiv.symm ω)
  · intro K hK hKD p hp b
    rw [← cube_eq] at hKD
    refine (hlim K hK hKD p hp b).congr fun N ↦ ?_
    let := hP N
    rw [hM N, prod_env_map, lintegral_map_equiv]
    congr 1
    funext q
    simp only [prod_env_apply,
      MeasurableEquiv.symm_apply_apply]
    rw [shellPotential_eq (scaledShell_smooth (γ N) (m N) k q.1)]
    rfl

private theorem mixedResponse_ae_eq [NeZero d] (γ : ℝ) (m : ℤ) (k₀ k₁ : ℕ) (ω : Env d)
    (e : Vec d) :
    let J : ℕ → Vec d → Mat d := fun k x ↦ unitShell γ m k ω ((3 : ℝ) ^ k • x)
    responseGrad (fun x ↦ J k₀ x *ᵥ responseGrad (fun y ↦ J k₁ y *ᵥ e) x +
      J k₁ x *ᵥ responseGrad (fun y ↦ J k₀ y *ᵥ e) x)
      =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
    IntermittentField.shellResponseGrad (fun x ↦
      J k₀ x *ᵥ IntermittentField.shellResponseGrad (fun y ↦ J k₁ y *ᵥ e) x +
      J k₁ x *ᵥ IntermittentField.shellResponseGrad (fun y ↦ J k₀ y *ᵥ e) x) := by
  intro J
  have hV (k : ℕ) := responseGrad_ae_eq (fun x ↦ J k x *ᵥ e)
    (IntermittentField.sodir_unitShell_memLp γ m k (envEquiv ω) e)
  let F (R : (Vec d → Vec d) → Vec d → Vec d) := fun x ↦
    J k₀ x *ᵥ R (fun y ↦ J k₁ y *ᵥ e) x + J k₁ x *ᵥ R (fun y ↦ J k₀ y *ᵥ e) x
  have hFG : F responseGrad =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      F IntermittentField.shellResponseGrad := by
    filter_upwards [hV k₀, hV k₁] with x h₀ h₁
    simp only [F, h₀, h₁]
  have hFG' := hFG
  rw [cube_eq] at hFG'
  have hG : MemLp (F IntermittentField.shellResponseGrad) 2
      (volume.restrict (AnomalousScaling.cube (0 : Vec d) 0)) :=
    IntermittentField.scgrad_memLp_mixed γ m k₀ k₁ (envEquiv ω) e
  have hF := hG.ae_eq hFG'.symm
  exact (responseGrad_ae_eq _ hF).trans
    ((IntermittentField.sopath_srg_congr hF hG hFG') ▸ EventuallyEq.rfl)

private theorem pairMixed_eq [NeZero d] (γ : ℝ) (m : ℤ) (k₀ k₁ : ℕ) (ω : Env d)
    (e : Vec d) (φ : Vec d → Vec d) :
    (∫ x in cube (0 : Vec d) 0,
      responseGrad (fun y ↦ unitShell γ m k₀ ω ((3 : ℝ) ^ k₀ • y) *ᵥ responseGrad (fun z ↦ unitShell γ m k₁ ω ((3 : ℝ) ^ k₁ • z) *ᵥ e) y +
        unitShell γ m k₁ ω ((3 : ℝ) ^ k₁ • y) *ᵥ responseGrad (fun z ↦ unitShell γ m k₀ ω ((3 : ℝ) ^ k₀ • z) *ᵥ e) y) x ⬝ᵥ φ x) =
    ∫ x in AnomalousScaling.cube (0 : Vec d) 0,
      IntermittentField.shellResponseGrad (fun y ↦
        unitShell γ m k₀ ω ((3 : ℝ) ^ k₀ • y) *ᵥ IntermittentField.shellResponseGrad (fun z ↦ unitShell γ m k₁ ω ((3 : ℝ) ^ k₁ • z) *ᵥ e) y +
        unitShell γ m k₁ ω ((3 : ℝ) ^ k₁ • y) *ᵥ IntermittentField.shellResponseGrad (fun z ↦ unitShell γ m k₀ ω ((3 : ℝ) ^ k₀ • z) *ᵥ e) y) x ⬝ᵥ φ x := by
  rw [← cube_eq]
  exact integral_congr_ae ((mixedResponse_ae_eq γ m k₀ k₁ ω e).mono fun x hx ↦ congrArg (fun z ↦ z ⬝ᵥ φ x) hx)

private theorem scaledResponse_eq [NeZero d] (γ : ℝ) (m : ℤ) (k : ℕ) (ω : Env d) (e : Vec d) :
    responseC1 (fun x ↦ unitShell γ m k ω ((3 : ℝ) ^ k • x) *ᵥ e) =
      IntermittentField.shellResponseC1
        (fun x ↦ unitShell γ m k ω ((3 : ℝ) ^ k • x) *ᵥ e) :=
  responseC1_eq (scaledShell_smooth γ m k ω) e

private theorem scaledComposition_eq [NeZero d] (γ : ℝ) (m : ℤ) (k₀ k₁ : ℕ) (ω : Env d) (e : Vec d) :
    compositionPotential (fun x ↦ unitShell γ m k₀ ω ((3 : ℝ) ^ k₀ • x))
        (fun x ↦ unitShell γ m k₁ ω ((3 : ℝ) ^ k₁ • x)) e =
      IntermittentField.compositionPotential
        (fun x ↦ unitShell γ m k₀ ω ((3 : ℝ) ^ k₀ • x))
        (fun x ↦ unitShell γ m k₁ ω ((3 : ℝ) ^ k₁ • x)) e :=
  compositionPotential_eq (scaledShell_smooth γ m k₀ ω) (scaledShell_smooth γ m k₁ ω) e

private theorem e₁_eq (hd : 2 ≤ d) :
    e₁ d = Pi.single (⟨0, by omega⟩ : Fin d) 1 := by
  ext i
  simp [e₁, Pi.single_apply, Fin.ext_iff]

private theorem mixedNorm_congr {f g : Vec d → Vec d} (e : Vec d)
    (h : f =ᵐ[volume.restrict (cube (0 : Vec d) 0)] g) :
    sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x, (cube (0 : Vec d) 0).indicator f
        (WithLp.ofLp x) ⬝ᵥ (testMatrix Φ x *ᵥ e)) =
      MatrixChaos.sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x, (AnomalousScaling.cube (0 : Vec d) 0).indicator g
        (WithLp.ofLp x) ⬝ᵥ (MatrixChaos.testMatrix Φ x *ᵥ e)) := by
  have hD : MeasurableSet (cube (0 : Vec d) 0) := by
    rw [cube_eq]
    exact (AnomalousScaling.cube_isDomain (0 : Vec d) 0).1.measurableSet
  have hi : (cube (0 : Vec d) 0).indicator f =ᵐ[volume] (cube (0 : Vec d) 0).indicator g :=
    (ae_eq_restrict_iff_indicator_ae_eq hD).1 h
  have hh := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae hi
  rw [← cube_eq]
  have hp : (fun Φ ↦ ∫ x, (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ
      (testMatrix Φ x *ᵥ e)) = (fun Φ ↦ ∫ x, (cube (0 : Vec d) 0).indicator g (WithLp.ofLp x) ⬝ᵥ
      (MatrixChaos.testMatrix Φ x *ᵥ e)) := by
    funext Φ
    exact integral_congr_ae (hh.mono fun x hx ↦ by
      change _ ⬝ᵥ _ = _ ⬝ᵥ _
      rw [hx]
      rfl)
  rw [hp]
  rfl


private theorem sepNoise_lib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Mat d} {σS2 σΩ2 k₀}
    (hX : IsSepNoise P X σS2 σΩ2 k₀) : MatrixChaos.IsSepNoise P X σS2 σΩ2 k₀ :=
  ⟨hX.measurable, hX.gaussian, hX.centred, hX.continuous, hX.traceless, hX.cov⟩

private theorem sepChaos_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Mat d} {σS2 σΩ2 k₀}
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    sepChaos P X β t x = MatrixChaos.sepChaos (sepNoise_lib hX) β t x := by
  have hl := MatrixChaos.sepChaos_spec (sepNoise_lib hX) β t x
  have he : ∃ L : Ω →ₘ[P] Mat d,
      TendstoInL2 P (fun n : ℕ ↦ eulerProduct (fun s ω ↦ X s ω x) β t (2 ^ n)) atTop L :=
    ⟨_, hl.1⟩
  exact hl.2 _ (Classical.epsilon_spec he)

private theorem eq_inviscid_of_ex [NeZero d] {P : Measure (Env d)} {γ cstar : ℝ}
    (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hP : IsShellModel P γ cstar)
    (hA : ∀ᵐ ω ∂(toModel hd hγ hc one_pos hP).P.toMeasure,
      ∀ (m : ℤ) (ξ : Vec d), ∃! u, IntermittentField.IsInviscidLimit m ξ ω u) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d),
      inviscidSolution m ξ ω = IntermittentField.inviscidSolution m ξ (envEquiv ω) := by
  filter_upwards [ae_isInviscidLimit_iff hd hγ hc hP, ae_of_lib hd hγ hc one_pos hP hA]
    with ω hω hAω m ξ
  have hex := hAω m ξ
  have hε : IsInviscidLimit m ξ ω (inviscidSolution m ξ ω) :=
    Classical.epsilon_spec ⟨Classical.choose hex, (hω m ξ _).2 (Classical.choose_spec hex).1⟩
  rw [IntermittentField.inviscidSolution, dite_eq_left hex]
  exact (Classical.choose_spec hex).2 _ ((hω m ξ _).1 hε)

private theorem pair_inviscid_eq [NeZero d] (ω : Env d)
    (hu : ∀ (m : ℤ) (ξ : Vec d), inviscidSolution m ξ ω =
      IntermittentField.inviscidSolution m ξ (envEquiv ω))
    (Φ : EuclideanSpace ℝ (Fin d) → Mat d) :
    signedGradientPairing ω Φ = IntermittentField.signedGradientPairing (envEquiv ω) Φ := by
  simp only [signedGradientPairing, IntermittentField.signedGradientPairing, hu, cube_eq]
  rfl

private theorem markedPair_congr (d : ℕ) [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (m : ℤ)
    (k₀ : ℕ) (ω : Env d) (xstar : Vec d) (φ : Vec d → Vec d)
    {G G' : Vec d → Mat d} (h : G =ᵐ[volume.restrict (cube (0 : Vec d) 0)] G') :
    let L (k : ℕ) := fderiv ℝ (responseC1 fun y ↦
      unitShell γ m k ω ((3 : ℝ) ^ k • y) *ᵥ e₁ d) xstar (e₂ d hd)
    let L' (k : ℕ) := fderiv ℝ (IntermittentField.shellResponseC1 fun y ↦
      IntermittentField.unitShell γ m k (envEquiv ω) ((3 : ℝ) ^ k • y) *ᵥ e₁ d) xstar (e₂ d hd)
    (∫ x in cube (0 : Vec d) 0, (G x *ᵥ e₁ d) ⬝ᵥ φ x) * L k₀ * L (k₀ + 1) =
      (∫ x in AnomalousScaling.cube (0 : Vec d) 0, (G' x *ᵥ e₁ d) ⬝ᵥ φ x) * L' k₀ * L' (k₀ + 1) := by
  dsimp only
  simp only [scaledResponse_eq, ← cube_eq]
  rw [integral_congr_ae (h.mono fun x hx ↦ congrArg (fun A : Mat d ↦ (A *ᵥ e₁ d) ⬝ᵥ φ x) hx :
    (fun x ↦ (G x *ᵥ e₁ d) ⬝ᵥ φ x) =ᵐ[volume.restrict (cube 0 0)]
      (fun x ↦ (G' x *ᵥ e₁ d) ⬝ᵥ φ x))]
  simp only [unitShell_eq]

/-- The effective diffusivity is the unique positive limit in its defining characterization. -/
theorem effectiveDiffusivity_wellPosed (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar ν : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar)
    (hν : 0 < ν) (m : ℤ) :
    IsEffectiveDiffusivity P ν m (effectiveDiffusivity P ν m) ∧
      ∀ s, IsEffectiveDiffusivity P ν m s → s = effectiveDiffusivity P ν m := by
  let : NeZero d := ⟨by omega⟩
  have hs := isEffectiveDiffusivity_sigmaBar hd hγ hcstar hν hP m
  rw [effectiveDiffusivity_eq hd hγ hcstar hν hP m]
  refine ⟨hs, fun s h ↦ ?_⟩
  let e : Vec d := Pi.single 0 1
  have he : vnorm e = 1 := by
    change ‖(WithLp.toLp 2 e : EuclideanSpace ℝ (Fin d))‖ = 1
    change ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1
    simp
  have hh := congrArg ENNReal.toReal (tendsto_nhds_unique (h.2 e he) (hs.2 e he))
  simpa only [ENNReal.toReal_ofReal h.1.le, ENNReal.toReal_ofReal hs.1.le] using hh

/-- The weak Poisson response exists, and the potential and gradient are unique modulo null sets. -/
theorem responseGrad_wellPosed [NeZero d] (F : Vec d → Vec d)
    (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0))) :
    ∃ v, IsResponse F (v, responseGrad F) ∧
      ∀ s, IsResponse F s → s.1 =ᵐ[volume.restrict (cube (0 : Vec d) 0)] v ∧
        s.2 =ᵐ[volume.restrict (cube (0 : Vec d) 0)] responseGrad F := by
  have hF' := hF
  rw [cube_eq] at hF'
  let s := Classical.epsilon (IsResponse F)
  have hs : IsResponse F s := Classical.epsilon_spec ⟨_, isResponse_shell hF'⟩
  have hseq := IsResponse.ae_eq_shell hF' hs
  refine ⟨s.1, hs, fun t ht ↦ ?_⟩
  have hteq := IsResponse.ae_eq_shell hF' ht
  rw [cube_eq]
  exact ⟨hteq.1.trans hseq.1.symm, hteq.2.trans hseq.2.symm⟩

/-- The C¹ response to a C² shell times a vector exists and is unique, including its values used in the marks. -/
theorem responseC1_wellPosed [NeZero d] (J : Vec d → Mat d) (hJ : ContDiff ℝ 2 J) (e : Vec d) :
    IsC1Response (fun x ↦ J x *ᵥ e) (responseC1 fun x ↦ J x *ᵥ e) ∧
      ∀ v, IsC1Response (fun x ↦ J x *ᵥ e) v → v = responseC1 fun x ↦ J x *ᵥ e := by
  rw [responseC1_eq hJ e]
  let F : Vec d → Vec d := fun x ↦ J x *ᵥ e
  have hF : MemLp F 2 (volume.restrict (AnomalousScaling.cube (0 : Vec d) 0)) :=
    IntermittentField.sodir_memLp_of_continuous (by fun_prop)
  have he := IntermittentField.existsUnique_isShellResponseC1 J hJ e
  have hs := IntermittentField.isShellResponseC1_shellResponseC1 he.exists
  exact ⟨(isC1Response_iff F hF _).2 hs, fun v hv ↦ he.unique ((isC1Response_iff F hF v).1 hv) hs⟩

/-- Existence and uniqueness of the continuous separable ordered chaos at each point and finite cutoff. -/
theorem sepChaos_wellPosed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Mat d)
    (σS2 σΩ2 : ℝ) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (β : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    let IsLimit := fun L : Ω →ₘ[P] Mat d ↦
      TendstoInL2 P (fun n : ℕ ↦ eulerProduct (fun s ω ↦ X s ω x) β t (2 ^ n)) atTop L
    IsLimit (sepChaos P X β t x) ∧ ∀ L, IsLimit L → L = sepChaos P X β t x := by
  have hl := MatrixChaos.sepChaos_spec (sepNoise_lib hX) β t x
  have hex : ∃ L : Ω →ₘ[P] Mat d,
      TendstoInL2 P (fun n : ℕ ↦ eulerProduct (fun s ω ↦ X s ω x) β t (2 ^ n)) atTop L := ⟨_, hl.1⟩
  have hs : TendstoInL2 P (fun n : ℕ ↦ eulerProduct (fun s ω ↦ X s ω x) β t (2 ^ n)) atTop
      (sepChaos P X β t x) :=
    Classical.epsilon_spec hex
  exact ⟨hs, fun L hL ↦ (hl.2 L hL).trans (hl.2 _ hs).symm⟩

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- Theorem 3.11(a), (e.F.second). The mixed second variation has an O(γ³ᐟ²) remainder. -/
theorem secondVariation_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (K : ℕ) (hK : 2 ≤ K) :
    ∀ q : ℝ, 2 ≤ q → ∃ C γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ k₀ k₁ : ℕ, k₀ < k₁ → k₁ < K →
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ ν : ℝ, 0 < ν → ∀ (m : ℤ) (e : Vec d), e ⬝ᵥ e = 1 →
        let J : ℕ → Env d → Vec d → Mat d := fun k ω x ↦
          unitShell γ m k ω ((3 : ℝ) ^ k • x)
        let t : ℕ → ℝ := fun k ↦ (3 : ℝ) ^ (γ * ((m : ℝ) - k)) / effectiveDiffusivity P ν m
        let V : ℕ → Env d → Vec d → Vec d := fun k ω ↦
          responseGrad (fun x ↦ J k ω x *ᵥ e)
        let A : Env d → Vec d → Vec d := fun ω ↦
          responseGrad (fun x ↦ J k₀ ω x *ᵥ V k₁ ω x + J k₁ ω x *ᵥ V k₀ ω x)
        (∫⁻ ω, sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x,
            (cube (0 : Vec d) 0).indicator
              (fun y ↦ secondVariation ν m k₀ k₁ ω y *ᵥ e - (t k₀ * t k₁) • A ω y)
              (WithLp.ofLp x) ⬝ᵥ (testMatrix Φ x *ᵥ e)) ^ q ∂P) ^ (1 / q) ≤
          ENNReal.ofReal (C * γ ^ (3 / 2 : ℝ)) := by
  let : NeZero d := ⟨by omega⟩
  intro q hq
  obtain ⟨C, γ₀, hγ₀, H⟩ := IntermittentField.secondVariation_rate d hd cstar hcstar K hK q hq
  refine ⟨C, min γ₀ (1 / 4), lt_min hγ₀ (by norm_num), min_le_right _ _, ?_⟩
  intro k₀ k₁ hk hlt γ hγ hle P hP hR ν hν m e he
  have hγ' := And.intro hγ ((le_min_iff.mp hle).2)
  let M := toModel hd hγ' hcstar.1 hν hP
  have hl := H k₀ k₁ hk hlt γ hγ ((le_min_iff.mp hle).1) M
    (isShellModel_toModel ..) (isRotationInvariant_toModel hd hγ' hcstar.1 hν hP hR) m e he
  dsimp only at hl ⊢
  rw [show M.P.toMeasure = P.map envEquiv from rfl, lintegral_map_equiv] at hl
  rw [effectiveDiffusivity_eq hd hγ' hcstar.1 hν hP]
  convert hl using 2
  apply lintegral_congr_ae
  filter_upwards [ae_secondVariation hd hγ' hcstar.1 hν hP m k₀ k₁ hk] with ω hω
  congr 1
  apply mixedNorm_congr e
  filter_upwards [hω, mixedResponse_ae_eq γ m k₀ k₁ ω e] with x hx hA
  rw [hx, hA]
  rfl

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- Theorem 3.11(a), second sentence. The rescaled variation converges to the mixed response. -/
theorem tendsto_secondVariation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ k₁ : ℕ) (hk : k₀ < k₁) (μ₀ : Measure (Shell d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hγ0 : Tendsto γ atTop (𝓝 0))
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N))
    (hlaw : ∀ N, (P N).map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (ν : ℕ → ℝ) (hν : ∀ N, 0 < ν N)
    (ρ₀ : ℝ) (hρ₀ : 0 ≤ ρ₀)
    (hϱ : Tendsto (fun N ↦ molecularRatio (ν N) (γ N) cstar (m N)) atTop (𝓝 ρ₀))
    (e : Vec d) (he : e ⬝ᵥ e = 1) (q : ℝ) (hq : 2 ≤ q) :
    let J : ℕ → ℕ → Env d → Vec d → Mat d := fun N k ω x ↦
      unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
    let V : ℕ → ℕ → Env d → Vec d → Vec d := fun N k ω ↦
      responseGrad (fun x ↦ J N k ω x *ᵥ e)
    let A : ℕ → Env d → Vec d → Vec d := fun N ω ↦
      responseGrad (fun x ↦ J N k₀ ω x *ᵥ V N k₁ ω x + J N k₁ ω x *ᵥ V N k₀ ω x)
    let c₀ : ℝ := (cstar * (1 + ρ₀)) ^ (-(1 / 2 : ℝ))
    Tendsto (fun N ↦ ∫⁻ ω, sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x,
        (cube (0 : Vec d) 0).indicator
          (fun y ↦ (γ N)⁻¹ • (secondVariation (ν N) (m N) k₀ k₁ ω y *ᵥ e) -
            c₀ ^ 2 • A N ω y)
          (WithLp.ofLp x) ⬝ᵥ (testMatrix Φ x *ᵥ e)) ^ q ∂(P N))
      atTop (𝓝 0) := by
  let : NeZero d := ⟨by omega⟩
  let M N := toModel hd (hγ N) hcstar.1 (hν N) (hP N)
  have hl := IntermittentField.tendsto_secondVariation d hd cstar hcstar k₀ k₁ hk
    (μ₀.map shellEquiv) γ (fun N ↦ (hγ N).1) hγ0 M (fun _ ↦ isShellModel_toModel ..)
    (fun N ↦ isRotationInvariant_toModel hd (hγ N) hcstar.1 (hν N) (hP N) (hRot N))
    (fun N ↦ model_marginal hd (hγ N) hcstar.1 (hν N) (hP N) (hlaw N))
    m ρ₀ hρ₀ hϱ e he q hq
  refine hl.congr fun N ↦ ?_
  dsimp only
  rw [show (M N).P.toMeasure = (P N).map envEquiv from rfl, lintegral_map_equiv]
  symm
  apply lintegral_congr_ae
  filter_upwards [ae_secondVariation hd (hγ N) hcstar.1 (hν N) (hP N) (m N) k₀ k₁ hk] with ω hω
  congr 1
  apply mixedNorm_congr e
  filter_upwards [hω, mixedResponse_ae_eq (γ N) (m N) k₀ k₁ ω e] with x hx hA
  rw [hx, hA]
  rfl

/-- Theorem 3.11(b). The signed derivative of the composition converges in both orders. -/
theorem tendsto_composition_signedDerivative (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ k₁ : ℕ) (hk : k₀ < k₁) (μ₀ : Measure (Shell d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hγ0 : Tendsto γ atTop (𝓝 0))
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hlaw : ∀ N, (P N).map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (c₀ : ℝ) :
    ∀ {Ω₀ Ω₁ : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] (Q₀ : Measure Ω₀) (Q₁ : Measure Ω₁)
      [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
      (Φ₀ : ℕ → Bool → Env d → Ω₀ → Vec d → Vec d)
      (Φ₁ : ℕ → Bool → Env d → Ω₁ → Vec d → Vec d),
      IsSingleShellMap P γ m k₀ c₀ Q₀ Φ₀ → IsSingleShellMap P γ m k₁ c₀ Q₁ Φ₁ →
    ∀ (e : Vec d) (p : ℝ), 1 ≤ p →
    ∀ w : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w →
      tsupport w ⊆ cube (0 : Vec d) 0 →
      let J : ℕ → ℕ → Env d → Vec d → Mat d := fun N k ω x ↦
        unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
      let divw : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ w y l) x (Pi.single l 1)
      let pairD : (Vec d → Vec d) → ℝ := fun F ↦ -∫ x, e ⬝ᵥ F x * divw x
      let δ : ((Bool → Bool → Vec d → Vec d)) → Vec d → Vec d := fun U x ↦
        (1 / 4 : ℝ) • (U true true x - U true false x - U false true x + U false false x)
      Tendsto (fun N ↦ ∫⁻ q, ‖(γ N)⁻¹ * pairD (δ fun s₀ s₁ ↦
            Φ₀ N s₀ q.1 q.2.1 ∘ Φ₁ N s₁ q.1 q.2.2) +
          c₀ ^ 2 * ∫ x, compositionPotential (J N k₀ q.1) (J N k₁ q.1) e x * divw x‖ₑ ^ p
          ∂((P N).prod (Q₀.prod Q₁))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ∫⁻ q, ‖(γ N)⁻¹ * pairD (δ fun s₀ s₁ ↦
            Φ₁ N s₁ q.1 q.2.2 ∘ Φ₀ N s₀ q.1 q.2.1) +
          c₀ ^ 2 * ∫ x, compositionPotential (J N k₁ q.1) (J N k₀ q.1) e x * divw x‖ₑ ^ p
          ∂((P N).prod (Q₀.prod Q₁))) atTop (𝓝 0) := by
  let : NeZero d := ⟨by omega⟩
  intro Ω₀ Ω₁ _ _ Q₀ Q₁ _ _ Φ₀ Φ₁ hΦ₀ hΦ₁ e p hp w hw hcomp hsub
  let M N := toModel hd (hγ N) hcstar.1 one_pos (hP N)
  have hM (N) : (M N).P.toMeasure = (P N).map envEquiv := rfl
  have hprob (N) := (hP N).isProbabilityMeasure
  have h := IntermittentField.tendsto_composition_signedDerivative d hd cstar hcstar k₀ k₁ hk
    (μ₀.map shellEquiv) γ (fun N ↦ (hγ N).1) hγ0 M (fun _ ↦ isShellModel_toModel ..)
    (fun N ↦ model_marginal hd (hγ N) hcstar.1 one_pos (hP N) (hlaw N)) m c₀ Q₀ Q₁
    _ _ (singleShellMap_lib hM hprob Q₀ hΦ₀) (singleShellMap_lib hM hprob Q₁ hΦ₁)
    e p hp w hw hcomp ((cube_eq _ _) ▸ hsub)
  refine ⟨h.1.congr fun N ↦ ?_, h.2.congr fun N ↦ ?_⟩ <;>
    let := hprob N <;>
    simp only [hM, prod_env_map, lintegral_map_equiv, prod_env_apply, MeasurableEquiv.symm_apply_apply, scaledComposition_eq] <;>
    simp only [unitShell_eq]

/-- Theorem 3.11(b), (e.F.difference). The difference is the gradient of the zero-trace Poisson solution. -/
theorem coefficient_difference [NeZero d] (γ : ℝ) (m : ℤ) (k₀ k₁ : ℕ) (ω : Env d)
    (e : Vec d) :
    let J : ℕ → Vec d → Mat d := fun k x ↦ unitShell γ m k ω ((3 : ℝ) ^ k • x)
    let v : ℕ → Vec d → ℝ := fun k ↦ responseC1 fun x ↦ J k x *ᵥ e
    let ψ₁ : Vec d → Vec d := shellPotential (J k₁)
    let b : ℕ → Vec d → Vec d := fun k x a ↦ ∑ l, fderiv ℝ (fun y ↦ J k y l a) x (Pi.single l 1)
    let V : ℕ → Vec d → Vec d := fun k ↦ responseGrad fun x ↦ J k x *ᵥ e
    let A : Vec d → Vec d :=
      responseGrad fun x ↦ J k₀ x *ᵥ V k₁ x + J k₁ x *ᵥ V k₀ x
    let zc : Vec d → ℝ := compositionPotential (J k₀) (J k₁) e
    let f : Vec d → ℝ := fun x ↦
      2 * ∑ a, ∑ l, fderiv ℝ (fun y ↦ ψ₁ y a) x (Pi.single l 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ (v k₀) y (Pi.single a 1)) x (Pi.single l 1) -
        ψ₁ x ⬝ᵥ (fun l ↦ fderiv ℝ (fun y ↦ b k₀ y ⬝ᵥ e) x (Pi.single l 1)) +
        b k₀ x ⬝ᵥ (fun a ↦ fderiv ℝ (v k₁) x (Pi.single a 1))
    MemLp f 2 (volume.restrict (cube (0 : Vec d) 0)) ∧
    ∃ (z : Vec d → ℝ) (Dz : Vec d → Vec d), IsH10 (cube 0 0) z Dz ∧
      (∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), Dz x = A x - grad zc x) ∧
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), IsH10 (cube 0 0) u Du →
        (∫ x in cube (0 : Vec d) 0, Dz x ⬝ᵥ Du x) =
          ∫ x in cube (0 : Vec d) 0, f x * u x := by
  intro J v ψ₁ b V A zc f
  have h := IntermittentField.coefficient_difference γ m k₀ k₁ (envEquiv ω) e
  dsimp only at h
  simp only [← unitShell_eq] at h
  simp only [← scaledResponse_eq, ← scaledComposition_eq,
    ← shellPotential_eq (scaledShell_smooth γ m k₁ ω)] at h
  obtain ⟨hf, z, hz, hzweak⟩ := h
  have hD := (AnomalousScaling.cube_isDomain (0 : Vec d) 0).1
  obtain ⟨u, hu, hDu⟩ := response_trace_rep z
  rw [← cube_eq] at hf
  refine ⟨hf, u.toH1Function.toFun, u.toH1Function.grad, ?_, ?_, ?_⟩
  · rw [cube_eq]
    exact (isH10_iff hD).2 ⟨u, rfl, rfl⟩
  · have hA := mixedResponse_ae_eq γ m k₀ k₁ ω e
    rw [cube_eq] at hA ⊢
    filter_upwards [hz, hDu, hA] with x hx hux hAx
    change u.toH1Function.grad x = _
    calc
      _ = _ := hux
      _ = _ := hx
      _ = _ := congrArg (· - grad zc x) hAx.symm
  · intro test Dtest ht
    rw [cube_eq] at ht
    obtain ⟨w, hw, hDw⟩ := (isH10_iff hD).1 ht
    have hg := response_trace_grad_ae w
    have hv := w.toH1Function.coeFn_toScalarL2
    rw [cube_eq]
    calc
      _ = ∫ x in AnomalousScaling.cube (0 : Vec d) 0,
          Homogenization.vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x)
            (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function w)) x) :=
        integral_congr_ae (by
          filter_upwards [hDu, hg] with x hx hy
          change _ ⬝ᵥ Dtest x = traceGrad z x ⬝ᵥ traceGrad (ZeroTraceSobolev.ofH10Function w) x
          rw [hx, hy, hDw])
      _ = ∫ x in AnomalousScaling.cube (0 : Vec d) 0, f x * ZeroTraceSobolev.toL2
          (ZeroTraceSobolev.ofH10Function w) x := hzweak _
      _ = _ := integral_congr_ae (by
        rw [ZeroTraceSobolev.toL2_ofH10Function]
        filter_upwards [hv] with x hx
        exact congrArg (f x * ·) (hx.trans (congrFun hw x)))

/-- Theorem 3.11(c), (e.F.witness). The marked moments have different leading orders. -/
theorem markedMoment_witness (d : ℕ) (hd : 2 ≤ d) (μ₀ : Measure (Shell d)) :
    let e₁ : Vec d := IntermittencyChallenge.e₁ d
    ∃ I₀₁ : ℝ, 0 < I₀₁ ∧
      ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
        HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
        (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
      ∃ C : ℝ, ∀ k₀ : ℕ, ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        P.map (fun ω ↦ ω 0) = μ₀ → ∀ m : ℤ,
        let J : ℕ → Env d → Vec d → Mat d := fun k ω x ↦
          unitShell γ m k ω ((3 : ℝ) ^ k • x)
        let V : ℕ → Env d → Vec d → Vec d := fun k ω ↦
          responseGrad fun x ↦ J k ω x *ᵥ e₁
        let L : ℕ → Env d → ℝ := fun k ω ↦
          fderiv ℝ (responseC1 fun x ↦ J k ω x *ᵥ e₁) xstar (e₂ d hd)
        let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
        let lap𝔥 : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ φ y l) x (Pi.single l 1)
        let 𝔐A : ℝ := ∫ ω, (∫ x in cube (0 : Vec d) 0,
            responseGrad (fun y ↦ J k₀ ω y *ᵥ V (k₀ + 1) ω y + J (k₀ + 1) ω y *ᵥ V k₀ ω y) x ⬝ᵥ
              φ x) * L k₀ ω * L (k₀ + 1) ω ∂P
        let 𝔐C : ℕ → ℕ → ℝ := fun i j ↦ ∫ ω, (-∫ x in cube (0 : Vec d) 0,
            compositionPotential (J i ω) (J j ω) e₁ x * lap𝔥 x) * L k₀ ω * L (k₀ + 1) ω
              ∂P
        let r : ℝ := ((3 : ℝ) ^ k₀)⁻¹
        let d₀₁ : ℝ := 2 * (d + 1) * (d + 3) / ((3 : ℝ) ^ d * d * (d + 2) * (d + 4))
        |𝔐A + d₀₁ * I₀₁ * r ^ d| ≤ C * r ^ (d + 1) ∧
          |𝔐C k₀ (k₀ + 1)| + |𝔐C (k₀ + 1) k₀| ≤ C * r ^ (d + 2) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨I, hI, H⟩ := IntermittentField.markedMoment_witness d hd (μ₀.map shellEquiv)
  dsimp only
  refine ⟨I, hI, fun xstar hx 𝔥 h𝔥 hs hsub ha ↦ ?_⟩
  obtain ⟨C, hC⟩ := H xstar ((cube_eq _ _) ▸ hx) 𝔥 h𝔥 hs ((cube_eq _ _) ▸ hsub)
    (by simpa only [e₁_eq hd] using ha)
  refine ⟨C, fun k₀ cstar hc hc' γ hγ hγ' P hP hR hμ m ↦ ?_⟩
  let M := toModel hd ⟨hγ, hγ'⟩ hc one_pos hP
  have hi := hC k₀ cstar hc hc' γ hγ M (isShellModel_toModel ..)
    (isRotationInvariant_toModel hd ⟨hγ, hγ'⟩ hc one_pos hP hR)
    (model_marginal hd ⟨hγ, hγ'⟩ hc one_pos hP hμ) m
  dsimp only at hi ⊢
  simp only [pairMixed_eq, scaledResponse_eq, scaledComposition_eq]
  simp only [unitShell_eq, cube_eq, e₁_eq hd, e₂]
  simpa only [show M.P.toMeasure = P.map envEquiv from rfl, integral_map_equiv] using hi

/-- Theorem 3.11(c), consequence of (e.F.witness). Both marked composition moments differ from the response. -/
theorem exists_markedMoment_ne (d : ℕ) (hd : 2 ≤ d) (μ₀ : Measure (Shell d)) :
    let e₁ : Vec d := IntermittencyChallenge.e₁ d
    ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
      HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
      (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
    ∃ kstar : ℕ, ∀ k₀ : ℕ, kstar ≤ k₀ → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        P.map (fun ω ↦ ω 0) = μ₀ → ∀ m : ℤ,
        let J : ℕ → Env d → Vec d → Mat d := fun k ω x ↦
          unitShell γ m k ω ((3 : ℝ) ^ k • x)
        let V : ℕ → Env d → Vec d → Vec d := fun k ω ↦
          responseGrad fun x ↦ J k ω x *ᵥ e₁
        let L : ℕ → Env d → ℝ := fun k ω ↦
          fderiv ℝ (responseC1 fun x ↦ J k ω x *ᵥ e₁) xstar (e₂ d hd)
        let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
        let lap𝔥 : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ φ y l) x (Pi.single l 1)
        let 𝔐A : ℝ := ∫ ω, (∫ x in cube (0 : Vec d) 0,
            responseGrad (fun y ↦ J k₀ ω y *ᵥ V (k₀ + 1) ω y + J (k₀ + 1) ω y *ᵥ V k₀ ω y) x ⬝ᵥ
              φ x) * L k₀ ω * L (k₀ + 1) ω ∂P
        let 𝔐C : ℕ → ℕ → ℝ := fun i j ↦ ∫ ω, (-∫ x in cube (0 : Vec d) 0,
            compositionPotential (J i ω) (J j ω) e₁ x * lap𝔥 x) * L k₀ ω * L (k₀ + 1) ω
              ∂P
        𝔐A ≠ 𝔐C k₀ (k₀ + 1) ∧ 𝔐A ≠ 𝔐C (k₀ + 1) k₀ := by
  let : NeZero d := ⟨by omega⟩
  dsimp only
  intro xstar hx 𝔥 h𝔥 hs hsub ha
  obtain ⟨kstar, H⟩ := IntermittentField.exists_markedMoment_ne d hd (μ₀.map shellEquiv)
    xstar ((cube_eq _ _) ▸ hx) 𝔥 h𝔥 hs ((cube_eq _ _) ▸ hsub)
    (by simpa only [e₁_eq hd] using ha)
  refine ⟨kstar, fun k₀ hk cstar hc hc' γ hγ hγ' P hP hR hμ m ↦ ?_⟩
  let M := toModel hd ⟨hγ, hγ'⟩ hc one_pos hP
  have hi := H k₀ hk cstar hc hc' γ hγ M (isShellModel_toModel ..)
    (isRotationInvariant_toModel hd ⟨hγ, hγ'⟩ hc one_pos hP hR)
    (model_marginal hd ⟨hγ, hγ'⟩ hc one_pos hP hμ) m
  dsimp only at hi ⊢
  simp only [pairMixed_eq, scaledResponse_eq, scaledComposition_eq]
  simp only [unitShell_eq, cube_eq, e₁_eq hd, e₂]
  simpa only [show M.P.toMeasure = P.map envEquiv from rfl, integral_map_equiv] using hi

/-- Theorem 3.11(c), (e.F.marked). Signed and unsigned marked expectations agree and converge after rescaling. -/
theorem tendsto_markedMoment_gradMatrix (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ : ℕ) (μ₀ : Measure (Shell d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hγ0 : Tendsto γ atTop (𝓝 0))
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N))
    (hlaw : ∀ N, (P N).map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (ν : ℕ → ℝ) (hν : ∀ N, 0 < ν N)
    (ρ₀ : ℝ) (hρ₀ : 0 ≤ ρ₀)
    (hϱ : Tendsto (fun N ↦ molecularRatio (ν N) (γ N) cstar (m N)) atTop (𝓝 ρ₀)) :
    let e₁ : Vec d := IntermittencyChallenge.e₁ d
    ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
      HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
      (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
    let J : ℕ → ℕ → Env d → Vec d → Mat d := fun N k ω x ↦
      unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
    let V : ℕ → ℕ → Env d → Vec d → Vec d := fun N k ω ↦
      responseGrad fun x ↦ J N k ω x *ᵥ e₁
    let L : ℕ → ℕ → Env d → ℝ := fun N k ω ↦
      fderiv ℝ (responseC1 fun x ↦ J N k ω x *ᵥ e₁) xstar (e₂ d hd)
    let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
    let markB : ℕ → Env d → ℝ := fun N ω ↦
      (∫ x in cube (0 : Vec d) 0, (gradMatrix (ν N) (m N) ω ((3 : ℝ) ^ (m N) • x) *ᵥ e₁) ⬝ᵥ
        φ x) * L N k₀ ω * L N (k₀ + 1) ω
    let markδB : ℕ → Env d → ℝ := fun N ω ↦
      (∫ x in cube (0 : Vec d) 0, (secondVariation (ν N) (m N) k₀ (k₀ + 1) ω x *ᵥ e₁) ⬝ᵥ
        φ x) * L N k₀ ω * L N (k₀ + 1) ω
    let 𝔐A : ℕ → ℝ := fun N ↦ ∫ ω, (∫ x in cube (0 : Vec d) 0,
        responseGrad (fun y ↦ J N k₀ ω y *ᵥ V N (k₀ + 1) ω y + J N (k₀ + 1) ω y *ᵥ V N k₀ ω y) x ⬝ᵥ
          φ x) * L N k₀ ω * L N (k₀ + 1) ω ∂(P N)
    let c₀ : ℝ := (cstar * (1 + ρ₀)) ^ (-(1 / 2 : ℝ))
    (∀ N, Integrable (markB N) (P N) ∧ Integrable (markδB N) (P N) ∧
      ∫ ω, markB N ω ∂(P N) = ∫ ω, markδB N ω ∂(P N)) ∧
    Tendsto (fun N ↦ (γ N)⁻¹ * ∫ ω, markB N ω ∂(P N) - c₀ ^ 2 * 𝔐A N)
      atTop (𝓝 0) := by
  let : NeZero d := ⟨by omega⟩
  dsimp only
  intro xstar hx 𝔥 h𝔥 hs hsub ha
  let M N := toModel hd (hγ N) hcstar.1 (hν N) (hP N)
  have hM (N) : (M N).P.toMeasure = (P N).map envEquiv := rfl
  have H := IntermittentField.tendsto_markedMoment_gradMatrix d hd cstar hcstar k₀
    (μ₀.map shellEquiv) γ (fun N ↦ (hγ N).1) hγ0 M (fun _ ↦ isShellModel_toModel ..)
    (fun N ↦ isRotationInvariant_toModel hd (hγ N) hcstar.1 (hν N) (hP N) (hRot N))
    (fun N ↦ model_marginal hd (hγ N) hcstar.1 (hν N) (hP N) (hlaw N)) m ρ₀ hρ₀ hϱ
    xstar ((cube_eq _ _) ▸ hx) 𝔥 h𝔥 hs ((cube_eq _ _) ▸ hsub)
    (by simpa only [e₁_eq hd] using ha)
  dsimp only at H ⊢
  simp only [← e₁_eq hd] at H
  let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
  have hB (N : ℕ) : ∀ᵐ ω ∂P N,
      ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
        gradMatrix (ν N) (m N) ω ((3 : ℝ) ^ m N • x) =
          IntermittentField.gradMatrix (hν N) (m N) (envEquiv ω) ((3 : ℝ) ^ m N • x) := by
    filter_upwards [ae_gradMatrix hd (hγ N) hcstar.1 (hν N) (hP N)] with ω hω
    exact (response_dilation (m N)).ae (by rw [← cube_eq]; exact hω (m N))
  have hδ (N) := ae_secondVariation hd (hγ N) hcstar.1 (hν N) (hP N) (m N) k₀ (k₀ + 1) (by omega)
  have hpairB (N) := (hB N).mono (fun ω hω ↦ markedPair_congr d hd (m N) k₀ ω xstar φ (γ := γ N) hω)
  have hpairδ (N) := (hδ N).mono (fun ω hω ↦ markedPair_congr d hd (m N) k₀ ω xstar φ (γ := γ N) hω)
  dsimp only [e₂] at hpairB hpairδ
  refine ⟨fun N ↦ ?_, H.2.congr fun N ↦ ?_⟩
  · have h := H.1 N
    simp only [hM, integrable_map_equiv, integral_map_equiv] at h
    exact ⟨h.1.congr (Filter.EventuallyEq.symm (hpairB N)), h.2.1.congr (Filter.EventuallyEq.symm (hpairδ N)),
      (integral_congr_ae (hpairB N)).trans (h.2.2.trans (integral_congr_ae (hpairδ N)).symm)⟩
  · simp only [hM, integral_map_equiv]
    congr 1
    · exact congrArg ((γ N)⁻¹ * ·) (integral_congr_ae (hpairB N)).symm
    · simp only [pairMixed_eq, scaledResponse_eq, e₂]
      simp only [unitShell_eq]

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- Theorem 3.11(c). The marked composition limits hold for either order, also with the extra inner map. -/
theorem tendsto_markedMoment_composition (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ : ℕ) (μ₀ : Measure (Shell d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hγ0 : Tendsto γ atTop (𝓝 0))
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hlaw : ∀ N, (P N).map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (c₀ : ℝ) :
    let e₁ : Vec d := IntermittencyChallenge.e₁ d
    ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
      HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
      (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
    ∀ (n : ℕ) (ι : Fin n → ℕ), Function.Injective ι → ∀ j₀ j₁ : Fin n, ι j₀ = k₀ → ι j₁ = k₀ + 1 →
    ∀ {Ω' : Fin n → Type} [∀ j, MeasurableSpace (Ω' j)] (Q : ∀ j, Measure (Ω' j))
      [∀ j, IsProbabilityMeasure (Q j)]
      (Φ : ∀ j, ℕ → Bool → Env d → Ω' j → Vec d → Vec d),
      (∀ j, IsSingleShellMap P γ m (ι j) c₀ (Q j) (Φ j)) →
    let J : ℕ → ℕ → Env d → Vec d → Mat d := fun N k ω x ↦
      unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
    let L : ℕ → ℕ → Env d → ℝ := fun N k ω ↦
      fderiv ℝ (responseC1 fun x ↦ J N k ω x *ᵥ e₁) xstar (e₂ d hd)
    let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
    let lap𝔥 : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ φ y l) x (Pi.single l 1)
    let 𝔐C : ℕ → ℕ → ℕ → ℝ := fun N i j ↦ ∫ ω, (-∫ x in cube (0 : Vec d) 0,
        compositionPotential (J N i ω) (J N j ω) e₁ x * lap𝔥 x) * L N k₀ ω * L N (k₀ + 1) ω
          ∂(P N)
    let U : ℕ → Bool → Bool → Env d → (∀ j, Ω' j) → Vec d → Vec d :=
      fun N s₀ s₁ ω ω' ↦ (List.ofFn fun j : Fin n ↦
        Φ j N (if j = j₀ then s₀ else if j = j₁ then s₁ else true) ω (ω' j)).foldl
          (fun F g ↦ g ∘ F) id
    let δ : (Bool → Bool → Vec d → Vec d) → Vec d → Vec d := fun F x ↦
      (1 / 4 : ℝ) • (F true true x - F true false x - F false true x + F false false x)
    let pairD : (Vec d → Vec d) → ℝ := fun F ↦ -∫ x in cube (0 : Vec d) 0, e₁ ⬝ᵥ F x * lap𝔥 x
    (j₁ < j₀ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2) *
        L N k₀ q.1 * L N (k₀ + 1) q.1 ∂((P N).prod (Measure.pi Q)) -
        c₀ ^ 2 * 𝔐C N k₀ (k₀ + 1)) atTop (𝓝 0)) ∧
    (j₀ < j₁ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2) *
        L N k₀ q.1 * L N (k₀ + 1) q.1 ∂((P N).prod (Measure.pi Q)) -
        c₀ ^ 2 * 𝔐C N (k₀ + 1) k₀) atTop (𝓝 0)) ∧
    ∀ {Ω'' : Type} [MeasurableSpace Ω''] (R : Measure Ω'') [IsProbabilityMeasure R]
      (Ψ : ℕ → Ω'' → Vec d → Vec d),
      (∀ N, Measurable fun q : Ω'' × Vec d ↦ Ψ N q.1 q.2) →
      (∀ N ω'', Set.MapsTo (Ψ N ω'') (cube (0 : Vec d) 0) (cube (0 : Vec d) 0)) →
      (∃ p : ℝ, 2 < p ∧ ∀ K' : Set (Vec d), IsCompact K' → K' ⊆ cube (0 : Vec d) 0 →
        ∃ C : ℝ, ∀ N, lintegral (volume.restrict K') (fun x ↦ lintegral R (fun ω'' ↦ ‖Ψ N ω'' x - x‖ₑ ^ p)) ≤
          ENNReal.ofReal (C * γ N ^ (p / 2))) →
      (j₁ < j₀ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦
          U N s₀ s₁ q.1 q.2.1 ∘ Ψ N q.2.2) * L N k₀ q.1 * L N (k₀ + 1) q.1
          ∂((P N).prod ((Measure.pi Q).prod R)) -
          c₀ ^ 2 * 𝔐C N k₀ (k₀ + 1)) atTop (𝓝 0)) ∧
      (j₀ < j₁ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦
          U N s₀ s₁ q.1 q.2.1 ∘ Ψ N q.2.2) * L N k₀ q.1 * L N (k₀ + 1) q.1
          ∂((P N).prod ((Measure.pi Q).prod R)) -
          c₀ ^ 2 * 𝔐C N (k₀ + 1) k₀) atTop (𝓝 0)) := by
  let : NeZero d := ⟨by omega⟩
  dsimp only
  intro xstar hx 𝔥 h𝔥 hs hsub ha n ι hι j₀ j₁ hj₀ hj₁ Ω' _ Q _ Φ hΦ
  let M N := toModel hd (hγ N) hcstar.1 one_pos (hP N)
  have hM (N) : (M N).P.toMeasure = (P N).map envEquiv := rfl
  have hprob (N) := (hP N).isProbabilityMeasure
  have h := IntermittentField.tendsto_markedMoment_composition d hd cstar hcstar k₀
    (μ₀.map shellEquiv) γ (fun N ↦ (hγ N).1) hγ0 M (fun _ ↦ isShellModel_toModel ..)
    (fun N ↦ model_marginal hd (hγ N) hcstar.1 one_pos (hP N) (hlaw N)) m c₀
    xstar ((cube_eq _ _) ▸ hx) 𝔥 h𝔥 hs ((cube_eq _ _) ▸ hsub)
    (by simpa only [e₁_eq hd] using ha) n ι hι j₀ j₁ hj₀ hj₁ Q _
    (fun j ↦ singleShellMap_lib hM hprob (Q j) (hΦ j))
  refine ⟨fun hlt ↦ (h.1 hlt).congr fun N ↦ ?_, fun hlt ↦ (h.2.1 hlt).congr fun N ↦ ?_,
    ?_⟩
  · let := hprob N
    simp only [hM, prod_env_map, integral_map_equiv, prod_env_apply, MeasurableEquiv.symm_apply_apply, scaledResponse_eq,
      scaledComposition_eq, cube_eq, e₁_eq hd, e₂]
    simp only [unitShell_eq]
  · let := hprob N
    simp only [hM, prod_env_map, integral_map_equiv, prod_env_apply, MeasurableEquiv.symm_apply_apply, scaledResponse_eq,
      scaledComposition_eq, cube_eq, e₁_eq hd, e₂]
    simp only [unitShell_eq]
  · intro Ω'' _ R _ Ψ hΨm hΨD hΨp
    obtain ⟨H₀, H₁⟩ := h.2.2 R Ψ hΨm (by simpa only [cube_eq] using hΨD)
      (by simpa only [cube_eq] using hΨp)
    refine ⟨fun hlt ↦ (H₀ hlt).congr fun N ↦ ?_, fun hlt ↦ (H₁ hlt).congr fun N ↦ ?_⟩ <;>
      let := hprob N <;>
      simp only [hM, prod_env_map, integral_map_equiv, prod_env_apply, MeasurableEquiv.symm_apply_apply, scaledResponse_eq,
        scaledComposition_eq, cube_eq, e₁_eq hd, e₂] <;>
      simp only [unitShell_eq]

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- *Quenched intermittency*, Proposition 3.7. Divergence-free tests distinguish the inviscid field from each of the two chaoses. -/
theorem not_separableChaos (d : ℕ) (hd : 2 ≤ d) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      (∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d),
          IsInviscidLimit m ξ ω (inviscidSolution m ξ ω) ∧
            ∀ u, IsInviscidLimit m ξ ω u → u = inviscidSolution m ξ ω) ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i j : Fin d,
        ∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂P = b * (1 : Mat d) i j) ∧
      let pair : Env d → (EuclideanSpace ℝ (Fin d) → Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
        fun ω w e ↦ b⁻¹ * signedGradientPairing ω (fun x ↦ Matrix.vecMulVec (w x) e)
      (∀ᵐ ω ∂P, ∀ (e : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w →
        tsupport w ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 →
        (∀ x, (jacobian w x).trace = 0) → pair ω w e = 0) ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → U.Nonempty →
        U ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 →
      ∃ w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ HasCompactSupport w ∧
        tsupport w ⊆ U ∧ (∀ x, (jacobian w x).trace = 0) ∧ w ≠ 0 ∧
        ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
          (∀ β : ℝ, β ≠ 0 → β ^ 2 < d →
            ∀ k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
            ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
              (X : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
              (E' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
              IsSepNoise P' X (1 / 2) (1 / 2) k₀ →
              IsJointVersion P' X β E' →
            ∀ Z : Ω' → ℝ, MemLp Z 2 P' →
              Tendsto (fun t : ℝ≥0 ↦
                eLpNorm (fun ω' ↦ (∫ x, w x ⬝ᵥ (E' t ω' x *ᵥ e)) - Z ω') 2 P') atTop (𝓝 0) →
              ¬ IdentDistrib (fun ω ↦ pair ω w e) Z P P') ∧
          ∀ k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
            ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
              (X : ℕ → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
              IsTriadicNoise P' X (1 / 2) (1 / 2) k₀ →
              (∀ k, @Measurable _ _ _ Matrix.instMeasurableSpace (Function.uncurry (X k))) →
            ∀ β : ℝ, 0 < |β| → |β| < α₀ →
            ∀ Z : Ω' → ℝ, MemLp Z 2 P' →
              Tendsto (fun N : ℕ ↦ eLpNorm (fun ω' ↦
                (∫ x, w x ⬝ᵥ (triadicE P' X β N ω' x *ᵥ e)) - Z ω') 2 P')
                atTop (𝓝 0) →
              ¬ IdentDistrib (fun ω ↦ pair ω w e) Z P P' := by
  obtain ⟨α₀, hα₀, htriadic⟩ := MatrixChaos.variance_triadic_lower_bound hd (1 : ℝ)
  refine ⟨α₀, hα₀, ?_⟩
  intro cstar hcstar
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γa, hγa, HA⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨γb, hγb, HB⟩ := IntermittentField.not_separableChaos d hd cstar hcstar
  obtain ⟨C, γc, _, hγc, HC⟩ := IntermittentField.integral_inviscidCellMatrix d hd cstar hcstar
  refine ⟨min (min γa γb) (min γc (1 / 4)),
    lt_min (lt_min hγa hγb) (lt_min hγc (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ hγ hle P hP hR
  have hγ' := And.intro hγ ((le_min_iff.mp (le_min_iff.mp hle).2).2)
  let M := toModel hd hγ' hcstar.1 one_pos hP
  have hmodel := isShellModel_toModel hd hγ' hcstar.1 one_pos hP
  have hrot := isRotationInvariant_toModel hd hγ' hcstar.1 one_pos hP hR
  have hA := HA γ hγ ((le_min_iff.mp (le_min_iff.mp hle).1).1) M hmodel hrot
  have hua := eq_inviscid_of_ex hd hγ' hcstar.1 hP hA
  have hcell := ae_inviscidCellMatrix hd hγ' hcstar.1 one_pos hP hA
  obtain ⟨b, hb, hzero, H⟩ := HB γ hγ ((le_min_iff.mp (le_min_iff.mp hle).1).2) M hmodel hrot
  obtain ⟨b', hb', hbcell⟩ := HC γ hγ ((le_min_iff.mp (le_min_iff.mp hle).2).1) |>.2 M hmodel hrot
  have hsmall := (HC γ hγ ((le_min_iff.mp (le_min_iff.mp hle).2).1)).1
  have hbb' : b = b' := by
    have h := (hb 0 0).symm.trans (hbcell 0 0).2
    simpa using h
  have hbpos : 0 < b := by
    rw [hbb']
    linarith [(abs_le.mp hb').1]
  have hmap : M.P.toMeasure = P.map envEquiv := rfl
  refine ⟨?_, b, hbpos, fun i j ↦ ?_, ?_, ?_⟩
  · filter_upwards [ae_of_lib hd hγ' hcstar.1 one_pos hP hA,
        ae_isInviscidLimit_iff hd hγ' hcstar.1 hP] with ω hω hiff m ξ
    obtain ⟨u, hu, huniq⟩ := hω m ξ
    have hs : IsInviscidLimit m ξ ω (inviscidSolution m ξ ω) :=
      Classical.epsilon_spec ⟨u, (hiff m ξ u).2 hu⟩
    exact ⟨hs, fun v hv ↦ (huniq v ((hiff m ξ v).1 hv)).trans
      (huniq _ ((hiff m ξ _).1 hs)).symm⟩
  · rw [← hb i j, hmap, integral_map_equiv]
    exact integral_congr_ae (hcell.mono fun ω hω ↦
      congrArg (fun A : Mat d ↦ A i j) (hω 0 (-2) 0))
  · filter_upwards [ae_of_lib hd hγ' hcstar.1 one_pos hP hzero, hua] with ω hω hu
    intro e w hw hc hs hdiv
    rw [pair_inviscid_eq ω hu]
    exact hω e w hw hc (by simpa only [cube_eq] using hs) hdiv
  · intro U hU hne hsub
    obtain ⟨w, hw, hcomp, hs, hdiv, hnzero, hlimits⟩ :=
      H U hU hne (by simpa only [cube_eq] using hsub)
    refine ⟨w, hw, hcomp, hs, hdiv, hnzero, fun e he ↦ ?_⟩
    obtain ⟨hcont, _⟩ := hlimits e he
    have hpair : ∀ᵐ ω ∂P, b⁻¹ * signedGradientPairing ω (fun x ↦ Matrix.vecMulVec (w x) e) =
        b⁻¹ * IntermittentField.signedGradientPairing (envEquiv ω) (fun x ↦ Matrix.vecMulVec (w x) e) :=
      hua.mono fun ω hu ↦ by rw [pair_inviscid_eq ω hu]
    have transport {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → ℝ}
        (h : IdentDistrib (fun ω ↦ b⁻¹ * signedGradientPairing ω (fun x ↦ Matrix.vecMulVec (w x) e))
          Z P P') :
        IdentDistrib (fun ω ↦ b⁻¹ * IntermittentField.signedGradientPairing ω
          (fun x ↦ Matrix.vecMulVec (w x) e)) Z M.P.toMeasure P' := by
      rw [hmap]
      obtain ⟨hm, hz, hmapeq⟩ := (IdentDistrib.of_ae_eq h.aemeasurable_fst hpair).symm.trans h
      refine ⟨?_, hz, ?_⟩
      · exact (envEquiv.measurableEmbedding.aemeasurable_map_iff).2 hm
      · rw [AEMeasurable.map_map_of_aemeasurable ((envEquiv.measurableEmbedding.aemeasurable_map_iff).2 hm)
          envEquiv.measurable.aemeasurable]
        exact hmapeq
    refine ⟨?_, ?_⟩
    · intro β hβ hβd k φ hk Ω' _ P' _ X E' hX hE Z hZ hlim h
      have hX' := sepNoise_lib hX
      have hE' : MatrixChaos.IsJointVersion hX' β E' := by
        refine ⟨hE.1, fun t x ↦ ?_⟩
        rw [← sepChaos_eq hX β t x]
        exact hE.2 t x
      exact hcont β hβ hβd k φ hk P' X hX' E' hE' Z hZ hlim (transport h)
    · intro k φ hk Ω' _ P' _ X hX hXm β hβ hβ' Z hZ hlim h
      have hX' : MatrixChaos.IsTriadicNoise P' X (1 / 2) (1 / 2) k :=
        ⟨hX.indep, hX.gaussian, hX.centred, hX.stationary, hX.traceless, hX.cov⟩
      have hk' : MatrixChaos.SatisfiesK2 k 1 φ := hk
      have hdiv' : ∀ x, (MatrixChaos.jacobian w x).trace = 0 := hdiv
      have hlim' : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω' ↦
          (∫ x, w x ⬝ᵥ (MatrixChaos.triadicE P' X β N ω' x *ᵥ e)) - Z ω') 2 P')
          atTop (𝓝 0) := hlim
      obtain ⟨_, hv⟩ := htriadic k φ hk' P' X hX' hXm β hβ hβ'
      obtain ⟨hp, _, hleZ⟩ := hv w hw hcomp hdiv' hnzero e he
      have hzero' : (fun ω ↦ b⁻¹ * IntermittentField.signedGradientPairing ω
          (fun x ↦ Matrix.vecMulVec (w x) e)) =ᵐ[M.P.toMeasure] (0 : (ℤ → ShellField d) → ℝ) :=
        hzero.mono fun ω hω ↦ hω e w hw hcomp (hs.trans (by simpa only [cube_eq] using hsub)) hdiv'
      have hvar := (transport h).variance_eq
      rw [ProbabilityTheory.variance_congr hzero', ProbabilityTheory.variance_zero] at hvar
      exact (hp.trans_le (hleZ Z hZ hlim')).ne' hvar.symm

end
end IntermittencyChallenge
end
