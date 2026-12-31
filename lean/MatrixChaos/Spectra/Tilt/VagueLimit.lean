module

public import MatrixChaos.Spectra.Tilt.RandomMeasure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import MatrixChaos.Energy.Vague.Tests
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Reconstruction of a random Radon measure from almost-sure convergence of test integrals. -/

public section

open MeasureTheory Set Filter Topology
open scoped CompactlySupported ENNReal

namespace MatrixChaos.Spectra

variable {V Ω : Type*} [MetricSpace V] [ProperSpace V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]

/-- Positive locally integrable random densities with almost-sure limits for each continuous
compactly supported test admit an almost-sure vague limit as a measurable random measure. -/
theorem exists_randomMeasure_of_test_tendsto (o : V) {P : Measure Ω}
    {ν : Measure V} [SFinite ν] {w : ℕ → Ω → V → ℝ}
    (hwm : ∀ j, Measurable (Function.uncurry (w j)))
    (hw : ∀ j ω x, 0 ≤ w j ω x)
    (hi : ∀ j, ∀ᵐ ω ∂P, LocallyIntegrable (w j ω) ν)
    (ht : ∀ f : C_c(V, ℝ), ∀ᵐ ω ∂P, ∃ l : ℝ,
      Tendsto (fun j => ∫ x, f x * w j ω x ∂ν) atTop (𝓝 l)) :
    ∃ σ : Ω → Measure V, Measurable σ ∧ (∀ ω, IsLocallyFiniteMeasure (σ ω)) ∧
      ∀ᵐ ω ∂P, ∀ f : C_c(V, ℝ),
        Tendsto (fun j => ∫ x, f x * w j ω x ∂ν) atTop (𝓝 (∫ x, f x ∂σ ω)) := by
  classical
  obtain ⟨g, _, htests⟩ := Energy.exists_vague_convergence_tests o
  let good (ω : Ω) (μ : Measure V) := IsLocallyFiniteMeasure μ ∧ ∀ f : C_c(V, ℝ),
    Tendsto (fun j => ∫ x, f x * w j ω x ∂ν) atTop (𝓝 (∫ x, f x ∂μ))
  have hg : ∀ᵐ ω ∂P, ∃! μ, good ω μ := by
    filter_upwards [ae_all_iff.2 hi, ae_all_iff.2 fun n => ht (g n)] with ω hω hconv
    have hint (j : ℕ) (f : C_c(V, ℝ)) : Integrable (fun x => f x * w j ω x) ν :=
      (hω j).integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport
    let T (j : ℕ) : C_c(V, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f => ∫ x, f x * w j ω x ∂ν
        map_add' := fun f g => by
          simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply, add_mul]
          exact integral_add (hint j f) (hint j g)
        map_smul' := fun c f => by
          simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, mul_assoc]
          exact integral_const_mul _ _ }
    have hpos (j : ℕ) (f : C_c(V, ℝ)) (hf : 0 ≤ f) : 0 ≤ T j f :=
      integral_nonneg fun x => mul_nonneg (hf x) (hw j ω x)
    choose l hl using htests atTop T hpos hconv
    let L : C_c(V, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := l
        map_add' := fun f g => tendsto_nhds_unique (hl (f + g)) (by
          simp only [map_add]
          exact (hl f).add (hl g))
        map_smul' := fun c f => tendsto_nhds_unique (hl (c • f)) (by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply]
          exact (hl f).const_mul c) }
    have hL : ∀ f, 0 ≤ f → 0 ≤ L f :=
      fun f hf => ge_of_tendsto' (hl f) fun j => hpos j f hf
    let Λ := PositiveLinearMap.mk₀ L hL
    let μ := RealRMK.rieszMeasure Λ
    have hμ : good ω μ :=
      ⟨inferInstance, fun f => by
        rw [show μ = RealRMK.rieszMeasure Λ from rfl, RealRMK.integral_rieszMeasure]
        change Tendsto (fun j => T j f) atTop (𝓝 (l f))
        exact hl f⟩
    refine ⟨μ, hμ, fun ρ hρ => ?_⟩
    let := hρ.1
    let := hμ.1
    exact Measure.ext_of_integral_eq_on_compactlySupported fun f =>
      tendsto_nhds_unique (hρ.2 f) (hμ.2 f)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hg)
  let σ (ω : Ω) : Measure V :=
    if h : ω ∉ N then (show ∃! μ, good ω μ from by
      by_contra hn
      exact h (hN hn)).exists.choose else 0
  have hσ (ω : Ω) (hω : ω ∉ N) : good ω (σ ω) := by
    simp only [σ, dite_eq_left hω]
    exact Exists.choose_spec _
  have hfin (ω : Ω) : IsLocallyFiniteMeasure (σ ω) := by
    by_cases h : ω ∉ N
    · exact (hσ ω h).1
    · simp only [σ, dite_eq_right h]
      infer_instance
  refine ⟨σ, measurable_locallyFiniteMeasure_of_tests hfin (fun f => ?_), hfin, ?_⟩
  · let Q (j : ℕ) (ω : Ω) := ∫ x, f x * w j ω x ∂ν
    have hQ (j : ℕ) : Measurable (Q j) :=
      (((f.continuous.measurable.comp measurable_snd).mul
        (hwm j)).stronglyMeasurable.integral_prod_right').measurable
    apply measurable_of_tendsto_metrizable (f := fun j => Nᶜ.indicator (Q j))
      (fun j => (hQ j).indicator hNm.compl)
    refine tendsto_pi_nhds.2 fun ω => ?_
    by_cases hω : ω ∉ N
    · simpa only [Set.indicator_of_mem (Set.mem_compl hω)] using (hσ ω hω).2 f
    · simp only [Set.indicator_of_notMem (show ω ∉ Nᶜ from hω), σ, dite_eq_right hω, integral_zero_measure]
      exact tendsto_const_nhds
  exact (measure_eq_zero_iff_ae_notMem.1 hN0).mono fun ω hω => (hσ ω hω).2

end MatrixChaos.Spectra
