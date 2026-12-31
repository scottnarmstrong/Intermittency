module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import ScalarMultifractal.Constancy.Fibre
public import ScalarMultifractal.Constancy.Functional
public import ScalarMultifractal.Constancy.Measures
import QuenchedIntermittency.Flat.Analytic.Step1.Data
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # The energy functionals on almost every fibre of the small shells (Section 10.3)

Source: `sections/10-typical.tex:75-93`. The entries of `exists_fibre` are tested on a dense sequence of
functions. Here they are combined to the functionals `Λ_e`, for all directions `e` at once, and to that of
the trace, and identified with the energy measures on all of `C(D̄)`. -/

public section

open MeasureTheory Filter Set Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency QuenchedIntermittency.Flat

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

private theorem analytic_comb {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : Fin d → Fin d → E → G} (c : Fin d → Fin d → ℝ)
    (hF : ∀ i j, AnalyticOnNhd ℝ (F i j) univ) : AnalyticOnNhd ℝ (fun b ↦ ∑ i, ∑ j, c i j • F i j b) univ :=
  fun b hb ↦ Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦
    (hF i j b hb).fun_const_smul

/-- The integral over the closed cube of a measure which it carries. -/
private theorem integral_comap {ρ : Measure (Vec d)} (h : ρ (qiholder_Dbar d)ᶜ = 0)
    (g : C(qiholder_Dbar d, ℝ)) :
    ∫ x, g x ∂ρ.comap Subtype.val = ∫ v, g (qiflatS1_clamp v) ∂ρ := by
  have h' := integral_subtype_comap (μ := ρ) (s := qiholder_Dbar d)
    Metric.isClosed_closedBall.measurableSet fun v ↦ g (qiflatS1_clamp v)
  rw [Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 h |>.mono fun _ ↦ not_not.1)] at h'
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans h'
  exact congrArg g (Subtype.ext (qiflatS1_clamp_of_mem x.2).symm)

/-- **The energy functionals of the top shells** (Lemma 10.4). For almost every value of the shells below the scale `3^{-L}` (those of
`x`) there are maps `Λ_s : 𝓑 → C(D̄)^*`, for `s = some e`, `e ∈ ℝ^d`, and for the trace `s = none`, which are
real-analytic, constant on the cosets of the divergence-free fields and have nonnegative values, such that for almost every value of the other shells (those of `y`) and every `s`, the energy
measure `e·M_γ e`, or `tr M_γ`, on `D̄` is `Λ_s(K_L)`. -/
theorem exists_energy_functional (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ L : ℕ, ∀ᵐ x ∂M.P.toMeasure, ∃ Λ : Option (Vec d) → SkewC2 d → C(qiholder_Dbar d, ℝ) →L[ℝ] ℝ,
        (∀ s, AnalyticOnNhd ℝ (Λ s) univ) ∧
        (∀ s a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → Λ s a = Λ s b) ∧
        (∀ s b (g : C(qiholder_Dbar d, ℝ)), (∀ v, 0 ≤ g v) → 0 ≤ Λ s b g) ∧
        ∀ᵐ y ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ (resample L x y) E).PosSemidef, ∀ s g,
          Λ s (topShellSum L y) g = ∫ v, g v ∂(scalarMeasure s (μ (resample L x y)) hA).comap Subtype.val := by
  obtain ⟨γA, hγA, H⟩ := exists_fibre d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot μ hμ L ↦ ?_⟩
  obtain ⟨κ, -, -, hκ0, hκA⟩ := exists_family M hμ
  let g := TopologicalSpace.denseSeq C(qiholder_Dbar d, ℝ)
  filter_upwards [H γ hγ hle M hM hrot μ hμ g L, ae_ae_resample M L hκA] with x ⟨F, hF, hFi, hF0, hFy⟩ hx
  let Λ (s : Option (Vec d)) (b : SkewC2 d) : C(qiholder_Dbar d, ℝ) →L[ℝ] ℝ :=
    ∑ i, ∑ j, scalarCoeff s i j • F i j b
  have hΛ (s) : AnalyticOnNhd ℝ (Λ s) univ := analytic_comb (scalarCoeff s) hF
  have hrep : ∀ᵐ y ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ (resample L x y) E).PosSemidef, ∀ s g,
      Λ s (topShellSum L y) g = ∫ v, g v ∂(scalarMeasure s (μ (resample L x y)) hA).comap Subtype.val := by
    filter_upwards [hFy, hx] with y hy ⟨hA, hκ⟩
    refine ⟨hA, fun s ↦ ?_⟩
    have := isFiniteMeasure_scalarMeasure s hA
    have h0 : scalarMeasure s (μ (resample L x y)) hA (qiholder_Dbar d)ᶜ = 0 := hκ s ▸ hκ0 s _
    have : IsFiniteMeasure ((scalarMeasure s (μ (resample L x y)) hA).comap
      (Subtype.val : qiholder_Dbar d → Vec d)) := inferInstance
    suffices hL : ⇑(Λ s (topShellSum L y)) = measureFunctional
        ((scalarMeasure s (μ (resample L x y)) hA).comap (Subtype.val : qiholder_Dbar d → Vec d)) from
      fun g ↦ (congrFun hL g).trans (measureFunctional_apply _ g)
    refine (TopologicalSpace.denseRange_denseSeq C(qiholder_Dbar d, ℝ)).equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun m ↦ ?_)
    rw [Function.comp_apply, Function.comp_apply, measureFunctional_apply, integral_comap h0,
      integral_scalarMeasure s hA (hμ.1 _) (g := fun v ↦ g m (qiflatS1_clamp v))
        ((g m).continuous.comp qiflatS1_continuous_clamp) fun v ↦ (g m).norm_coe_le_norm _]
    simp only [← hy m, Λ, sum_apply, smul_apply, smul_eq_mul, g]
  refine ⟨Λ, hΛ, fun s a b hab ↦ by simp only [Λ, hFi _ _ a b hab], fun s b g hg ↦ ?_, hrep⟩
  have h (e : Vec d) : 0 ≤ ∑ i, ∑ j, scalarCoeff (some e) i j * F i j b g := hF0 e b g hg
  match s with
  | some e => simpa only [Λ, sum_apply, smul_apply, smul_eq_mul] using h e
  | none =>
    refine (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ h (basisVec k)).trans_eq ?_
    simp [Λ, sum_apply, scalarCoeff, basisVec, Pi.single_apply]

end ScalarMultifractal.Constancy
