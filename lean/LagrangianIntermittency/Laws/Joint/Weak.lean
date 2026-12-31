module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Convergence in law in the test-function form (§14)

The statements of the paper on laws along the path express convergence in law of `X_N` under `μ_N`
to `ν` as `∫⁻ f (X_N) dμ_N → ∫⁻ f dν` for every bounded continuous `f ≥ 0`. This file relates that
form to Mathlib's weak convergence, and proves continuous mapping at almost every continuity point
and Slutsky's lemma for sequences of different probability spaces.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace LagrangianIntermittency.Laws

variable {Ω E E' : Type*} [MeasurableSpace Ω] {μ : ℕ → Measure Ω}
  [∀ N, IsProbabilityMeasure (μ N)]

/-- The test-function form of convergence in law is weak convergence of the laws. -/
theorem lljoint_tendsto_iff [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ℕ → Ω → E} (hX : ∀ N, AEMeasurable (X N) (μ N)) {ν : Measure E}
    [IsProbabilityMeasure ν] :
    (∀ f : E →ᵇ ℝ≥0,
        Tendsto (fun N ↦ ∫⁻ ω, f (X N ω) ∂μ N) atTop (𝓝 (∫⁻ x, f x ∂ν))) ↔
      Tendsto (fun N ↦ ProbabilityMeasure.map (⟨μ N, inferInstance⟩ : ProbabilityMeasure Ω) (X N))
        atTop (𝓝 (⟨ν, inferInstance⟩ : ProbabilityMeasure E)) := by
  refine (forall_congr' fun f ↦ ?_).trans
    ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.symm
  have h : ∀ N, ∫⁻ ω, f (X N ω) ∂μ N = ∫⁻ x, f x ∂((μ N).map (X N)) := fun N ↦
    (lintegral_map' f.continuous.measurable.coe_nnreal_ennreal.aemeasurable (hX N)).symm
  simp only [h]
  exact Iff.rfl

/-- Continuous mapping theorem in the test-function form: the map need only be continuous at
`ν`-almost every point. -/
theorem lljoint_tendsto_comp [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace E'] [MeasurableSpace E']
    [BorelSpace E'] {X : ℕ → Ω → E} (hX : ∀ N, AEMeasurable (X N) (μ N)) {ν : Measure E}
    [IsProbabilityMeasure ν]
    (hlim : ∀ f : E →ᵇ ℝ≥0,
      Tendsto (fun N ↦ ∫⁻ ω, f (X N ω) ∂μ N) atTop (𝓝 (∫⁻ x, f x ∂ν)))
    {g : E → E'} (hg : Measurable g) (hgc : ∀ᵐ x ∂ν, ContinuousAt g x) :
    ∀ f : E' →ᵇ ℝ≥0,
      Tendsto (fun N ↦ ∫⁻ ω, f (g (X N ω)) ∂μ N) atTop (𝓝 (∫⁻ x, f (g x) ∂ν)) := by
  intro f
  have hgX : ∀ N, AEMeasurable (fun ω ↦ g (X N ω)) (μ N) := fun N ↦ hg.comp_aemeasurable (hX N)
  rw [← lintegral_map (f := fun y ↦ (f y : ℝ≥0∞)) (by fun_prop) hg]
  refine (lljoint_tendsto_iff hgX).2 ?_ f
  have hlaw := (lljoint_tendsto_iff hX).1 hlim
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_
  change limsup (fun N ↦ (μ N).map (fun ω ↦ g (X N ω)) F) atTop ≤ ν.map g F
  have hle : ∀ N, (μ N).map (fun ω ↦ g (X N ω)) F ≤ (μ N).map (X N) (closure (g ⁻¹' F)) := by
    intro N
    rw [Measure.map_apply_of_aemeasurable (hgX N) hF.measurableSet,
      Measure.map_apply_of_aemeasurable (hX N) isClosed_closure.measurableSet]
    exact measure_mono fun ω hω ↦ subset_closure (s := g ⁻¹' F) hω
  refine (limsup_le_limsup (.of_forall hle)).trans ?_
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlaw
    (isClosed_closure (s := g ⁻¹' F))
  change _ ≤ ν (closure (g ⁻¹' F)) at h
  refine h.trans ?_
  rw [Measure.map_apply hg hF.measurableSet]
  refine measure_mono_ae ?_
  filter_upwards [hgc] with x hx hmem
  have := hx.continuousWithinAt.mem_closure hmem (Set.mapsTo_preimage g F)
  rwa [hF.closure_eq] at this

/-- Slutsky's lemma in the test-function form: variables which are close in probability to a
sequence converging in law converge to the same law. -/
theorem lljoint_tendsto_of_dist [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] {X Y : ℕ → Ω → E} (hX : ∀ N, AEMeasurable (X N) (μ N))
    (hY : ∀ N, AEMeasurable (Y N) (μ N)) {ν : Measure E} [IsProbabilityMeasure ν]
    (hlim : ∀ f : E →ᵇ ℝ≥0,
      Tendsto (fun N ↦ ∫⁻ ω, f (X N ω) ∂μ N) atTop (𝓝 (∫⁻ x, f x ∂ν)))
    (hclose : ∀ ε > 0, Tendsto (fun N ↦ μ N {ω | ε < dist (X N ω) (Y N ω)}) atTop (𝓝 0)) :
    ∀ f : E →ᵇ ℝ≥0,
      Tendsto (fun N ↦ ∫⁻ ω, f (Y N ω) ∂μ N) atTop (𝓝 (∫⁻ x, f x ∂ν)) := by
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  refine (lljoint_tendsto_iff hY).2 (tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_)
  rintro F ⟨C, hC⟩ ⟨L, hL⟩
  have hXlaw : Tendsto (fun N ↦ ∫ x, F x ∂((μ N).map (X N))) atTop (𝓝 (∫ x, F x ∂ν)) :=
    tendsto_iff_forall_lipschitz_integral_tendsto.1 ((lljoint_tendsto_iff hX).1 hlim)
      F ⟨C, hC⟩ ⟨L, hL⟩
  change Tendsto (fun N ↦ ∫ x, F x ∂((μ N).map (Y N))) atTop (𝓝 (∫ x, F x ∂ν))
  have hF : Continuous F := hL.continuous
  have hmap : ∀ (Z : ℕ → Ω → E), (∀ N, AEMeasurable (Z N) (μ N)) →
      ∀ N, ∫ x, F x ∂((μ N).map (Z N)) = ∫ ω, F (Z N ω) ∂μ N := fun Z hZ N ↦
    integral_map (hZ N) hF.aestronglyMeasurable
  simp only [hmap X hX] at hXlaw
  simp only [hmap Y hY]
  have hint : ∀ (Z : ℕ → Ω → E), (∀ N, AEMeasurable (Z N) (μ N)) →
      ∀ N, Integrable (fun ω ↦ F (Z N ω)) (μ N) := by
    intro Z hZ N
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (μ N)
    refine Integrable.of_bound (hF.comp_aestronglyMeasurable (hZ N).aestronglyMeasurable)
      (‖F (Z N ω₀)‖ + C) (ae_of_all _ fun ω ↦ ?_)
    have h1 := (norm_le_norm_add_norm_sub' (F (Z N ω)) (F (Z N ω₀)))
    rw [← dist_eq_norm] at h1
    exact h1.trans (by gcongr; exact hC _ _)
  suffices Tendsto (fun N ↦ (∫ ω, F (Y N ω) ∂μ N) - ∫ ω, F (X N ω) ∂μ N) atTop (𝓝 0) by
    simpa using this.add hXlaw
  rw [Metric.tendsto_nhds]
  intro η hη
  set ε : ℝ := η / (2 * (L + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hreal : Tendsto (fun N ↦ C * (μ N).real {ω | ε < dist (X N ω) (Y N ω)}) atTop (𝓝 0) := by
    simpa [Measure.real] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hclose ε hεpos)).const_mul C
  filter_upwards [hreal.eventually_lt_const (half_pos hη)] with N hN
  set S : Set Ω := {ω | ε < dist (X N ω) (Y N ω)} with hS
  have hSm : NullMeasurableSet S (μ N) :=
    nullMeasurableSet_lt aemeasurable_const
      (continuous_dist.measurable.comp_aemeasurable ((hX N).prodMk (hY N)))
  have hSi : Integrable (S.indicator fun _ ↦ C) (μ N) :=
    (integrable_const C).indicator₀ hSm
  have hbound : ∀ ω, ‖F (Y N ω) - F (X N ω)‖ ≤ L * ε + S.indicator (fun _ ↦ C) ω := by
    intro ω
    rw [← dist_eq_norm]
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      exact (hC _ _).trans (le_add_of_nonneg_left (by positivity))
    · rw [Set.indicator_of_notMem hω, add_zero]
      refine (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
      rw [dist_comm]
      exact not_lt.1 hω
  rw [Real.dist_eq, sub_zero, ← integral_sub (hint Y hY N) (hint X hX N), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const _).add hSi)
    (ae_of_all _ hbound)).trans_lt ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hSi, integral_indicator₀ hSm, integral_const,
    setIntegral_const]
  simp only [probReal_univ, smul_eq_mul]
  have hLε : (L : ℝ) * ε < η / 2 := by
    have h1 : ((L : ℝ) + 1) * ε = η / 2 := by
      rw [hε]
      field_simp
    linarith [h1, add_mul (L : ℝ) 1 ε]
  rw [mul_comm] at hN
  linarith

end LagrangianIntermittency.Laws
