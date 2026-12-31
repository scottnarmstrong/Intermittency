module

public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import ScalarMultifractal.Constancy.Classes
public import ScalarMultifractal.Constancy.Fibre
public import ScalarMultifractal.Constancy.Measures
import QuenchedIntermittency.Flat.Analytic.Real.OfAnalytic
import QuenchedIntermittency.Flat.Analytic.Step1.Data
import ScalarMultifractal.Constancy.Functional
import ScalarMultifractal.Constancy.Gaussian
import ScalarMultifractal.Constancy.Tail
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # The zero-one law for the energy measures (Section 10.3)

Source: `sections/10-typical.tex:95-110`. Let `ρ` be the trace or a directional energy measure and let
`𝓘` be a class of measures determined by the null sets. For almost every value of the small shells, the
functional of `ρ` is an analytic function of the sum of the large shells. If one value of the functional
is outside the class, the separating functional is an analytic function which does not vanish
identically, hence is almost surely nonzero. So the event `ρ|_V ∈ 𝓘` is decided by the small shells. -/

public section

open MeasureTheory Filter Set Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency QuenchedIntermittency.Flat
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

private theorem measurable_clamp : Measurable (qiflatS1_clamp (d := d)) := qiflatS1_continuous_clamp.measurable

/-- A measure carried by the closed cube is recovered from its image on the cube. -/
private theorem map_val_map_clamp {ρ : Measure (Vec d)} (h : ρ (qiholder_Dbar d)ᶜ = 0) :
    (ρ.map qiflatS1_clamp).map (Subtype.val : qiholder_Dbar d → Vec d) = ρ := by
  rw [Measure.map_map measurable_subtype_coe measurable_clamp]
  have hae : (Subtype.val ∘ qiflatS1_clamp : Vec d → Vec d) =ᵐ[ρ] id := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
    exact qiflatS1_clamp_of_mem (not_not.1 hx)
  rw [Measure.map_congr hae, Measure.map_id]

variable [NeZero d]

omit [NeZero d] in
/-- The values of the functional of the energy measure on the resampled shells decide the class. -/
private theorem decided (hd : 2 ≤ d) {γ cG : ℝ} (hcG : 0 < cG) {M : ABKModel d} (hG : HasGaussianComponent M γ cG)
    {L : ℕ} (hL : 0 < L) {I : Measure (Vec d) → Prop} (hI : IsNullClass I) {V : Set (Vec d)} (hV : MeasurableSet V)
    {ρ : (ℤ → ShellField d) → Measure (Vec d)} (hρ : ∀ y, IsFiniteMeasure (ρ y))
    (hρ0 : ∀ y, ρ y (qiholder_Dbar d)ᶜ = 0) (c : Fin d → Fin d → ℝ)
    {F : Fin d → Fin d → SkewC2 d → C(qiholder_Dbar d, ℝ) →L[ℝ] ℝ}
    (hF : ∀ i j, AnalyticOnNhd ℝ (F i j) univ)
    (hFi : ∀ i j a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → F i j a = F i j b)
    (h : ∀ᵐ y ∂M.P.toMeasure, measureFunctional ((ρ y).map qiflatS1_clamp) =
      ∑ i, ∑ j, c i j • F i j (topShellSum L y)) :
    (∀ᵐ y ∂M.P.toMeasure, I ((ρ y).restrict V)) ∨ ∀ᵐ y ∂M.P.toMeasure, ¬ I ((ρ y).restrict V) := by
  have hJ := hI.map_restrict (f := (Subtype.val : qiholder_Dbar d → Vec d)) measurable_subtype_coe hV
  by_cases hex : ∃ y, measureFunctional ((ρ y).map qiflatS1_clamp) =
      ∑ i, ∑ j, c i j • F i j (topShellSum L y) ∧ ¬ I ((ρ y).restrict V)
  · right
    obtain ⟨y₀, hy₀, hn⟩ := hex
    rw [← map_val_map_clamp (hρ0 y₀)] at hn
    obtain ⟨ℓ, hℓ, hℓ0⟩ := hJ.exists_separating ((ρ y₀).map qiflatS1_clamp) hn
    let f (b : SkewC2 d) : ℝ := ∑ i, ∑ j, c i j * ℓ (F i j b)
    have hfe (b : SkewC2 d) : f b = ℓ (∑ i, ∑ j, c i j • F i j b) := by
      simp only [f, map_sum, map_smul, smul_eq_mul]
    have hℓa (Λ : C(qiholder_Dbar d, ℝ) →L[ℝ] ℝ) : AnalyticAt ℝ ℓ Λ :=
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := C(qiholder_Dbar d, ℝ) →L[ℝ] ℝ) (F := ℝ) ℓ Λ
    have hf : AnalyticOnNhd ℝ f univ := fun b _ ↦
      Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦
        analyticAt_const.mul ((hℓa _).comp (hF i j b trivial))
    filter_upwards [h, topShell_ae_ne_zero hd hcG hG hL (qianalytic_of_analyticOnNhd hf)
      (fun a b hab ↦ by simp only [f, hFi _ _ a b hab]) y₀ (by rwa [hfe, ← hy₀])] with y hy hne hIy
    rw [← map_val_map_clamp (hρ0 y)] at hIy
    exact hne (by rw [hfe, ← hy]; exact hℓ0 _ hIy)
  · left
    push Not at hex
    exact h.mono hex

/-- **The zero-one law.** For the trace or a directional energy measure `κ`, a class `I` of measures
determined by the null sets, and a Borel set `V`, the event `κ|_V ∈ I`, if it is measurable, has
probability zero or one. -/
theorem exists_zero_or_one (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ cG : ℝ, 0 < cG → HasGaussianComponent M γ cG →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (s : Option (Vec d)) (κ : (ℤ → ShellField d) → Measure (Vec d)), (∀ ω, IsFiniteMeasure (κ ω)) →
        (∀ ω, κ ω (qiholder_Dbar d)ᶜ = 0) →
        (∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef, κ ω = scalarMeasure s (μ ω) hA) →
      ∀ I : Measure (Vec d) → Prop, IsNullClass I → ∀ V : Set (Vec d), MeasurableSet V →
        MeasurableSet {ω | I ((κ ω).restrict V)} →
        M.P.toMeasure {ω | I ((κ ω).restrict V)} = 0 ∨ M.P.toMeasure {ω | I ((κ ω).restrict V)} = 1 := by
  obtain ⟨γA, hγA, H⟩ := exists_fibre d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot cG hcG hG μ hμ s κ hκ hκ0 hκA I hI V hV hm ↦
    zero_or_one_of_resample M hm fun L hL ↦ ?_⟩
  let g := TopologicalSpace.denseSeq C(qiholder_Dbar d, ℝ)
  filter_upwards [H γ hγ hle M hM hrot μ hμ g L, ae_ae_resample M L hκA] with x hx hxA
  obtain ⟨F, hF, hFi, -, hFy⟩ := hx
  refine decided hd hcG hG hL hI hV (ρ := fun y ↦ κ (resample L x y)) (fun y ↦ hκ _) (fun y ↦ hκ0 _)
    (scalarCoeff s) hF hFi ?_
  filter_upwards [hFy, hxA] with y hy hA
  obtain ⟨hA, hκy⟩ := hA
  refine DFunLike.coe_injective (Continuous.ext_on (TopologicalSpace.denseRange_denseSeq C(qiholder_Dbar d, ℝ))
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_)
  rintro _ ⟨m, rfl⟩
  have hint := integral_scalarMeasure s hA (hμ.1 _) (g := fun v : Vec d ↦ g m (qiflatS1_clamp v))
    ((g m).continuous.comp qiflatS1_continuous_clamp) fun x ↦ (g m).norm_coe_le_norm _
  rw [measureFunctional_apply, integral_map measurable_clamp.aemeasurable
    (TopologicalSpace.denseSeq C(qiholder_Dbar d, ℝ) m).continuous.aestronglyMeasurable, hκy]
  refine hint.trans ?_
  simp only [← hy, sum_apply, smul_apply, smul_eq_mul, g]

end ScalarMultifractal.Constancy
