module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import ScalarMultifractal.Constancy.ANStar.Defs
public import ScalarMultifractal.Constancy.Classes
public import ScalarMultifractal.Constancy.Measures
import QuenchedIntermittency.Flat.Analytic.Real.OfAnalytic
import ScalarMultifractal.Constancy.Analytic.Functional
import ScalarMultifractal.Constancy.Functional
import ScalarMultifractal.Constancy.Tail

/-! # The zero-one law for the energy measures under (AN*) (Proposition 10.6(b))

Source: `sections/10-typical.tex:98,102,123`. If the restriction of the energy measure to `V` is not
almost surely in the class on a fibre of the small shells, the energy functional is outside the class at
some point of the closed support of the law of `K_L`. The separating functional is then an analytic
function of `K_L` to which (AN*) applies. -/

public section

open MeasureTheory Filter Set Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency QuenchedIntermittency.Flat

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

private theorem map_comap_Dbar {ρ : Measure (Vec d)} (h : ρ (qiholder_Dbar d)ᶜ = 0) :
    (ρ.comap (Subtype.val : qiholder_Dbar d → Vec d)).map Subtype.val = ρ := by
  rw [map_comap_subtype_coe (s := qiholder_Dbar d) Metric.isClosed_closedBall.measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem ((measure_eq_zero_iff_ae_notMem.1 h).mono fun _ ↦ not_not.1)

/-- **The zero-one law under (AN*).** Let `κ` be a family of finite measures on the closed cube which are
almost surely the trace and the directional energy measures. For a class `I` of measures determined by the
null sets and a Borel set `V`, almost surely `κ_s|_V ∈ I` or almost surely `κ_s|_V ∉ I`. -/
theorem exists_ae_or_ae_not_of_ANStar (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → HasPropertyANStar M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ κ : Option (Vec d) → (ℤ → ShellField d) → Measure (Vec d), (∀ s ω, IsFiniteMeasure (κ s ω)) →
        (∀ s ω, κ s ω (qiholder_Dbar d)ᶜ = 0) →
        (∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          ∀ s, κ s ω = scalarMeasure s (μ ω) hA) →
      ∀ I : Measure (Vec d) → Prop, IsNullClass I → ∀ V : Set (Vec d), MeasurableSet V → ∀ s,
        MeasurableSet {ω | I ((κ s ω).restrict V)} →
        (∀ᵐ ω ∂M.P.toMeasure, I ((κ s ω).restrict V)) ∨ ∀ᵐ ω ∂M.P.toMeasure, ¬ I ((κ s ω).restrict V) := by
  obtain ⟨γA, hγA, H⟩ := exists_energy_functional d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot hAN μ hμ κ hκ hκ0 hκA I hI V hV s hm ↦ ?_⟩
  suffices h : M.P.toMeasure {ω | I ((κ s ω).restrict V)} = 0 ∨ M.P.toMeasure {ω | I ((κ s ω).restrict V)} = 1 from
    h.symm.imp (mem_ae_iff_prob_eq_one hm).2 measure_eq_zero_iff_ae_notMem.1
  refine zero_or_one_of_resample M hm fun L hL ↦ ?_
  filter_upwards [H γ hγ hle M hM hrot μ hμ L, ae_ae_resample M L hκA] with x ⟨Λ, hΛ, _, _, hrep⟩ hx
  refine or_iff_not_imp_left.2 fun hnot ↦ ?_
  let σ (y : ℤ → ShellField d) : Measure (qiholder_Dbar d) := (κ s (resample L x y)).comap Subtype.val
  have hσ (y) : IsFiniteMeasure (σ y) := inferInstance
  have hσκ (y) : (σ y).map Subtype.val = κ s (resample L x y) := map_comap_Dbar (hκ0 s _)
  have hΛσ : ∀ᵐ y ∂M.P.toMeasure, Λ s (topShellSum L y) = measureFunctional (σ y) := by
    filter_upwards [hrep, hx] with y ⟨_, hy⟩ ⟨_, hκy⟩
    refine ContinuousLinearMap.ext fun g ↦ (hy s g).trans ?_
    simp only [measureFunctional_apply, σ, hκy]
  have hsupp : ∀ᵐ y ∂M.P.toMeasure, topShellSum L y ∈ (M.P.toMeasure.map (topShellSum L)).support :=
    ae_of_ae_map (qibanach_measurable_topShellSum L).aemeasurable Measure.support_mem_ae
  obtain ⟨y₀, hy₀, hb, hΛ₀⟩ := ((not_eventually.1 hnot).and_eventually (hsupp.and hΛσ)).exists
  -- the functional is separated from the class at a point of the support
  obtain ⟨ℓ, hℓ₀, hℓ⟩ := (hI.map_restrict (f := (Subtype.val : qiholder_Dbar d → Vec d))
    measurable_subtype_coe hV).exists_separating (σ y₀) (by rwa [hσκ])
  have hℓa (φ : C(qiholder_Dbar d, ℝ) →L[ℝ] ℝ) : AnalyticAt ℝ ℓ φ :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := C(qiholder_Dbar d, ℝ) →L[ℝ] ℝ) (F := ℝ) ℓ φ
  have hf : AnalyticOnNhd ℝ (fun b ↦ ℓ (Λ s b)) univ := fun b hb ↦ (hℓa _).comp (hΛ s b hb)
  have hne := measure_eq_zero_iff_ae_notMem.1
    (hAN L hL _ (qianalytic_of_analyticOnNhd hf) ⟨_, hb, by rwa [hΛ₀]⟩)
  filter_upwards [hne, hΛσ] with y hy hyσ hIy
  refine hy ?_
  rw [hyσ]
  exact hℓ (σ y) (by rw [hσκ]; exact hIy)

end ScalarMultifractal.Constancy
