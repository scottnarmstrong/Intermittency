module

public import QuenchedIntermittency.Separation.CameronMartin.Shift
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_shellCoord
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import QuenchedIntermittency.Separation.CameronMartin.Shells
import QuenchedIntermittency.Flat.AN.Gaussian.Support
import AnomalousScaling.Exports.ShellPolish
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Second.Spectrum.Basic
import QuenchedIntermittency.Frozen.Defs.matEntries
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Covariance shifts of the shell support

A Cameron–Martin shift acts on the support of the centred Gaussian shell law.
This gives the support inclusion needed in Step 1 of the proof of Lemma 9.6
(`sections/07-flat.tex:133–134`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open QuenchedIntermittency.Separation
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Gaussian

variable {d : ℕ}

private theorem continuous_shell_add :
    Continuous fun p : ShellField d × ShellField d ↦ ShellField.add p.1 p.2 := by
  let _ : ContinuousAdd (Vec d →L[ℝ] Mat d) := ShellField.instContinuousAddVecMatCLM d
  have h₀ : Continuous fun g : ShellField d ↦ g.val.1 :=
    continuous_fst.comp continuous_subtype_val
  have h₁ : Continuous fun g : ShellField d ↦ g.val.2.1 :=
    (continuous_fst.comp continuous_snd).comp continuous_subtype_val
  have h₂ : Continuous fun g : ShellField d ↦ g.val.2.2 :=
    (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have h₀' : Continuous fun p : ShellField d × ShellField d ↦ (ShellField.add p.1 p.2).val.1 :=
    ContinuousMap.continuous_of_continuous_uncurry _ <|
      ((h₀.comp continuous_fst).comp continuous_fst).eval continuous_snd
        |>.add (((h₀.comp continuous_snd).comp continuous_fst).eval continuous_snd)
  have h₁' : Continuous fun p : ShellField d × ShellField d ↦ (ShellField.add p.1 p.2).val.2.1 :=
    ContinuousMap.continuous_of_continuous_uncurry _ <|
      ((h₁.comp continuous_fst).comp continuous_fst).eval continuous_snd
        |>.add (((h₁.comp continuous_snd).comp continuous_fst).eval continuous_snd)
  have h₂' : Continuous fun p : ShellField d × ShellField d ↦ (ShellField.add p.1 p.2).val.2.2 :=
    ContinuousMap.continuous_of_continuous_uncurry _ <|
      @Continuous.add (Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) _ _
        (ShellField.instContinuousAddVecVecMatCLM d) _ _ _ _
        (((h₂.comp continuous_fst).comp continuous_fst).eval continuous_snd)
        (((h₂.comp continuous_snd).comp continuous_fst).eval continuous_snd)
  exact (h₀'.prodMk (h₁'.prodMk h₂')).subtype_mk _

private abbrev ShellIndex (d : ℕ) := Vec d × Fin d × Fin d

/-- View the point evaluations as a continuous path in the spatial and discrete indices. -/
private noncomputable def shellCoordinatePath (g : ShellField d) : C(ShellIndex d, ℝ) :=
  ⟨fun t ↦ qicm_shellCoord t g, continuous_prod_of_discrete_right.2 fun p ↦
    (continuous_apply p.2).comp ((continuous_apply p.1).comp
      ((matEntries d).continuous.comp g.val.1.continuous))⟩

private theorem shellCoordinatePath_embedding :
    MeasurableEmbedding (shellCoordinatePath (d := d)) :=
  (ContinuousMap.measurable_iff_eval.2 fun t ↦
    ShellField.measurable_eval_entry t.1 t.2.1 t.2.2).measurableEmbedding fun _ _ e ↦
    ShellField.ext fun x ↦ Matrix.ext fun i j ↦
      congrArg (fun p : C(ShellIndex d, ℝ) ↦ p (x, i, j)) e

private theorem shellCoord_map_injective :
    Function.Injective (Measure.map fun g : ShellField d ↦ fun t : ShellIndex d ↦ qicm_shellCoord t g) := by
  have h := (MeasurableEquiv.continuousMapToFun (ShellIndex d) ℝ).measurableEmbedding.comp
    (shellCoordinatePath_embedding (d := d))
  intro μ ν e
  apply h.map_injective
  apply Measure.ext
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [Measure.map_apply h.measurable (ht.preimage measurable_subtype_coe),
    Measure.map_apply h.measurable (ht.preimage measurable_subtype_coe)]
  have hm : Measurable fun g : ShellField d ↦ fun t : ShellIndex d ↦ qicm_shellCoord t g :=
    Measurable.of_eval fun t ↦ ShellField.measurable_eval_entry t.1 t.2.1 t.2.2
  exact (Measure.map_apply hm ht).symm.trans ((congrArg (fun P ↦ P t) e).trans
    (Measure.map_apply hm ht))

private theorem shellZero_joint_gaussian (M : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure) (I : Finset (ShellIndex d)) :
    let ν := (ShellField.zeroShellLaw M.P).toMeasure.map
      (fun g ↦ I.restrict (fun t ↦ qicm_shellCoord t g))
    IsGaussian ν ∧ (∫ x, x ∂ν) = 0 := by
  let Y := fun g : ShellField d ↦ I.restrict (fun t ↦ qicm_shellCoord t g)
  have hY : Measurable Y := (Finset.measurable_restrict I).comp
    (.of_eval fun t ↦ ShellField.measurable_eval_entry t.1 t.2.1 t.2.2)
  let ν := M.P.toMeasure.map (Y ∘ fun ω ↦ ω 0)
  have he : (ShellField.zeroShellLaw M.P).toMeasure.map Y = ν := by
    change (M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω 0)).map Y = ν
    rw [Measure.map_map hY (measurable_pi_apply 0)]
  change IsGaussian ((ShellField.zeroShellLaw M.P).toMeasure.map Y) ∧
    (∫ x, x ∂((ShellField.zeroShellLaw M.P).toMeasure.map Y)) = 0
  rw [he]
  have hG : IsGaussian ν :=
    ((hg.1.comp_right fun t : ShellIndex d ↦ (0, t)).hasGaussianLaw I).isGaussian_map
  refine ⟨hG, ?_⟩
  have hm : Measurable (Y ∘ fun ω : ℤ → ShellField d ↦ ω 0) := hY.comp (measurable_pi_apply 0)
  funext t
  let L : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj t
  change L (∫ x, x ∂ν) = 0
  change L (∫ x, id x ∂ν) = 0
  rw [← L.integral_comp_comm (IsGaussian.integrable_id (μ := ν))]
  change ∫ x, L x ∂(M.P.toMeasure.map (Y ∘ fun ω ↦ ω 0)) = 0
  exact (integral_map hm.aemeasurable L.continuous.aestronglyMeasurable).trans (hg.2 (0, t))

private noncomputable def shellPairRotateFst (θ : ℝ) (p : ShellField d × ShellField d) : ShellField d :=
  ShellField.add (ShellField.scale (Real.cos θ) p.1) (ShellField.scale (Real.sin θ) p.2)

private theorem continuous_shellPairRotateFst (θ : ℝ) :
    Continuous (shellPairRotateFst (d := d) θ) :=
  continuous_shell_add.comp (((ShellField.continuous_scale _).comp continuous_fst).prodMk
    ((ShellField.continuous_scale _).comp continuous_snd))

private theorem shellZero_map_pairRotateFst (M : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure) (θ : ℝ) :
    let μ := (ShellField.zeroShellLaw M.P).toMeasure
    (μ.prod μ).map (shellPairRotateFst θ) = μ := by
  classical
  let μ := (ShellField.zeroShellLaw M.P).toMeasure
  let E := fun g : ShellField d ↦ fun t : ShellIndex d ↦ qicm_shellCoord t g
  have hE : Measurable E := .of_eval fun t ↦ ShellField.measurable_eval_entry t.1 t.2.1 t.2.2
  have hm := (continuous_shellPairRotateFst (d := d) θ).measurable
  apply shellCoord_map_injective (d := d)
  change ((μ.prod μ).map (shellPairRotateFst θ)).map E = μ.map E
  let P (I : Finset (ShellIndex d)) := μ.map (I.restrict ∘ E)
  refine IsProjectiveLimit.unique (P := P) (fun I ↦ ?_) (fun I ↦
    Measure.map_map (Finset.measurable_restrict I) hE)
  have hI : Measurable (I.restrict (π := fun _ : ShellIndex d ↦ ℝ)) := Finset.measurable_restrict I
  have hIE := hI.comp hE
  rw [Measure.map_map hI hE, Measure.map_map hIE hm]
  let R : ((I → ℝ) × (I → ℝ)) →L[ℝ] ((I → ℝ) × (I → ℝ)) :=
    ContinuousLinearMap.rotation θ
  have hR : Measurable R := R.continuous.measurable
  have hrot := shellZero_joint_gaussian M hg I
  have : IsGaussian (P I) := hrot.1
  have hmean : ∫ x, x ∂(P I) = 0 := hrot.2
  have hP : (P I).prod (P I) = (μ.prod μ).map (Prod.map (I.restrict ∘ E) (I.restrict ∘ E)) :=
    Measure.map_prod_map μ μ hIE hIE
  have hcompat : (I.restrict ∘ E) ∘ shellPairRotateFst θ =
      (Prod.fst ∘ R) ∘ Prod.map (I.restrict ∘ E) (I.restrict ∘ E) := by
    funext p t
    simp [E, R, shellPairRotateFst, qicm_shellCoord, ShellField.scale_apply,
      ContinuousLinearMap.rotation_apply]
  rw [hcompat, ← Measure.map_map (measurable_fst.comp hR) (hIE.prodMap hIE), ← hP,
    ← Measure.map_map measurable_fst hR, IsGaussian.map_rotation_eq_self (by exact hmean),
    Measure.map_fst_prod, measure_univ, one_smul]

private theorem shellZero_pairRotateFst_mem_support (M : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure) (θ : ℝ)
    {f g : ShellField d}
    (hf : f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support)
    (hg' : g ∈ (ShellField.zeroShellLaw M.P).toMeasure.support) :
    shellPairRotateFst θ (f, g) ∈ (ShellField.zeroShellLaw M.P).toMeasure.support := by
  have hc := continuous_shellPairRotateFst (d := d) θ
  rw [← shellZero_map_pairRotateFst M hg θ]
  exact qianG_support_map hc hc.measurable (qianG_support_prod hf hg')

/-- Zero lies in the support of the centred Gaussian shell-zero law in the local `C²` topology. -/
theorem shellZero_zero_mem_support (M : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure) :
    ShellField.zero d ∈ (ShellField.zeroShellLaw M.P).toMeasure.support := by
  obtain ⟨f, hf⟩ := Measure.nonempty_support
    (IsProbabilityMeasure.ne_zero (ShellField.zeroShellLaw M.P).toMeasure)
  have he : shellPairRotateFst (-(Real.pi / 4)) (f, f) = ShellField.zero d := by
    apply ShellField.ext
    intro x
    simp [shellPairRotateFst, ShellField.scale_apply, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [← he]
  exact shellZero_pairRotateFst_mem_support M hg _ hf hf

/-- The sum of two points of the centred Gaussian shell-zero support stays in the support. -/
theorem shellZero_add_mem_support (M : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure) {f g : ShellField d}
    (hf : f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support)
    (hg' : g ∈ (ShellField.zeroShellLaw M.P).toMeasure.support) :
    ShellField.add f g ∈ (ShellField.zeroShellLaw M.P).toMeasure.support := by
  let t := Real.pi / 4
  let u := shellPairRotateFst t (f, g)
  have hu := shellZero_pairRotateFst_mem_support M hg t hf hg'
  have he : shellPairRotateFst t (u, u) = ShellField.add f g := by
    apply ShellField.ext
    intro x
    simp only [u, t, shellPairRotateFst, ShellField.add_apply, ShellField.scale_apply,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [← add_smul, smul_add, smul_smul, smul_smul]
    have h : (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h, one_smul, one_smul]
  rw [← he]
  exact shellZero_pairRotateFst_mem_support M hg t hu hu

/-- Real scaling preserves the centred Gaussian shell-zero support. -/
theorem shellZero_scale_mem_support (M : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure) (c : ℝ) {f : ShellField d}
    (hf : f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support) :
    ShellField.scale c f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support := by
  have hz := shellZero_zero_mem_support M hg
  have hsmall (a : ℝ) (ha : |a| ≤ 1) {s : ShellField d}
      (hs : s ∈ (ShellField.zeroShellLaw M.P).toMeasure.support) :
      ShellField.scale a s ∈ (ShellField.zeroShellLaw M.P).toMeasure.support := by
    have e : shellPairRotateFst (Real.arccos a) (s, ShellField.zero d) = ShellField.scale a s := by
      apply ShellField.ext
      intro x
      simp [shellPairRotateFst, ShellField.scale_apply,
        Real.cos_arccos (abs_le.mp ha).1 (abs_le.mp ha).2]
    rw [← e]
    exact shellZero_pairRotateFst_mem_support M hg _ hs hz
  have hn : ∀ n : ℕ, ShellField.scale n f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support := by
    intro n
    induction n with
    | zero =>
      have e : ShellField.scale 0 f = ShellField.zero d := by
        apply ShellField.ext
        intro x
        simp [ShellField.scale_apply]
      simpa only [Nat.cast_zero, e] using hz
    | succ n ih =>
      have e : ShellField.scale (n + 1 : ℝ) f = ShellField.add (ShellField.scale n f) f := by
        apply ShellField.ext
        intro x
        simp [ShellField.scale_apply, add_smul]
      simpa only [← e, Nat.cast_succ] using shellZero_add_mem_support M hg ih hf
  obtain ⟨n, hn'⟩ := exists_nat_gt |c|
  have hnpos : (0 : ℝ) < n := (abs_nonneg c).trans_lt hn'
  have ha : |c / n| ≤ 1 := by
    rw [abs_div, abs_of_pos hnpos, div_le_one hnpos]
    exact hn'.le
  have e : ShellField.scale (c / n) (ShellField.scale n f) = ShellField.scale c f := by
    apply ShellField.ext
    intro x
    simp [ShellField.scale_apply, smul_smul, div_mul_cancel₀ _ hnpos.ne']
  rw [← e]
  exact hsmall _ ha (hn n)

/-- Stationarity transports zero-shell support along spatial translations. -/
theorem shellZero_translate_mem_support (M : ABKModel d) (z : Vec d) {f : ShellField d}
    (hf : f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support) :
    ShellField.translate z f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support := by
  have hm : (ShellField.zeroShellLaw M.P).toMeasure.map (ShellField.translate z) =
      (ShellField.zeroShellLaw M.P).toMeasure :=
    IntermittentField.sospec_stationary (M := M) rfl z
  rw [← hm]
  exact qianG_support_map (ShellField.continuous_translate z)
    (ShellField.measurable_translate z) hf

/-- Rotation invariance transports zero-shell support along orthogonal conjugations. -/
theorem shellZero_conj_mem_support (M : ABKModel d) (hR : IsRotationInvariant M) {R : Mat d}
    (hRo : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {f : ShellField d}
    (hf : f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support) :
    conjShell (matTranspose R) f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support := by
  rw [← hR R hRo]
  exact qianG_support_map (continuous_conjShell _) (measurable_conjShell _) hf

/-- Adding a shell-zero covariance vector sends points of the shell-zero support into itself. -/
theorem shellZero_add_covariance_mem_support (M : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure)
    {X : ShellField d → ℝ} (hX : MemLp X 2 (ShellField.zeroShellLaw M.P).toMeasure)
    (hXg : hX.toLp X ∈ qicm_gaussianSpace qicm_shellCoord (ShellField.zeroShellLaw M.P).toMeasure)
    {f s : ShellField d}
    (hf : ∀ x i j, f x i j = ∫ g, g x i j * X g ∂(ShellField.zeroShellLaw M.P).toMeasure)
    (hs : s ∈ (ShellField.zeroShellLaw M.P).toMeasure.support) :
    ShellField.add s f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support := by
  let F := qicm_shellShift M.gamma f 1 {0}
  obtain ⟨Y, hY, hYg, -, hF⟩ := qicm_exists_shellShift M hg hX hXg hf 1 {0}
  have hF0 : F 0 = f := by
    apply ShellField.ext
    intro x
    simp [F, qicm_shellShift_apply]
  let T := fun g : ShellField d ↦ ShellField.add g f
  have hT : Continuous T := continuous_shell_add.comp (continuous_id.prodMk continuous_const)
  have hmap : ((ShellField.zeroShellLaw M.P).toMeasure.map T) =
      (M.P.toMeasure.withDensity (qicm_density Y M.P.toMeasure)).map
        (fun ω : ℤ → ShellField d ↦ ω 0) := by
    have hm : Measurable fun ω : ℤ → ShellField d ↦ qicm_addShells ω F :=
      qicm_measurable_addShells.comp (measurable_id.prodMk measurable_const)
    change (M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω 0)).map T = _
    rw [← qicm_map_addShells M hg hY hYg hF, Measure.map_map hT.measurable (measurable_pi_apply 0),
      Measure.map_map (measurable_pi_apply 0) hm]
    congr 1
    funext ω
    change ShellField.add (ω 0) f = ShellField.add (ω 0) (F 0)
    rw [hF0]
  have hAC : ((ShellField.zeroShellLaw M.P).toMeasure.map T) ≪
      (ShellField.zeroShellLaw M.P).toMeasure := by
    rw [hmap]
    exact (withDensity_absolutelyContinuous _ _).map (measurable_pi_apply 0)
  exact hAC.support_mono (qianG_support_map hT hT.measurable hs)

end QuenchedIntermittency.Gaussian
