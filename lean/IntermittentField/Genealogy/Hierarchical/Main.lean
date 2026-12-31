module

public import IntermittentField.Genealogy.Hierarchical.L2
public import IntermittentField.Genealogy.Hierarchical.Mom
public import IntermittentField.Genealogy.Hierarchical.Anc
public import IntermittentField.Limits.Convergence.MatSpace
import IntermittentField.Limits.Convergence.PolyGrowth
import IntermittentField.Genealogy.Translated.Space

/-! # Convergence lemmas for the hierarchical cells (Theorem 3.6(b), `06:108-118`)

`gnhier_tendsto_integral_of_sq` (mean-square convergence gives convergence of means), `gnhier_weak`
(weak convergence of the cell laws from the `L²` clause), `gnhier_poly` (polynomial growth from weak convergence
and a bounded moment of order `max q 0 + 1`, by `cvlaw_polyGrowth_of_weak`), `gnhier_aemeasurable_Y`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

section

variable {d V : ℕ}

theorem gnhier_tendsto_integral_of_sq {ι : Type*} [MeasurableSpace ι] {π : ℕ → Measure ι}
    [∀ N, IsProbabilityMeasure (π N)] {f : ℕ → ι → ℝ} {c B : ℝ} (hf : ∀ N, Measurable (f N))
    (hB : ∀ N x, |f N x| ≤ B)
    (h : Tendsto (fun N ↦ ∫ x, (f N x - c) ^ 2 ∂π N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ x, f N x ∂π N) atTop (𝓝 c) := by
  have hint : ∀ N, Integrable (f N) (π N) := fun N ↦
    Integrable.of_bound (hf N).aestronglyMeasurable B (ae_of_all _ fun x ↦ by
      simpa using hB N x)
  have hint2 : ∀ N, Integrable (fun x ↦ (f N x - c) ^ 2) (π N) := fun N ↦
    Integrable.of_bound (((hf N).sub_const c).pow_const 2).aestronglyMeasurable ((B + |c|) ^ 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have : |f N x - c| ≤ B + |c| := (abs_sub _ _).trans (by linarith [hB N x])
        nlinarith [abs_nonneg (f N x - c), sq_abs (f N x - c)])
  have key : ∀ N (a : ℝ), 0 < a → |∫ x, f N x ∂π N - c| ≤ a / 2 + (∫ x, (f N x - c) ^ 2 ∂π N) / (2 * a) :=
    fun N a ha ↦ by
    have e : ∫ x, f N x ∂π N - c = ∫ x, (f N x - c) ∂π N := by
      rw [integral_sub (hint N) (integrable_const c)]; simp
    rw [e]
    have hpt : ∀ x, |f N x - c| ≤ a / 2 + (f N x - c) ^ 2 / (2 * a) := fun x ↦ by
      rw [← sub_nonneg]
      have : a / 2 + (f N x - c) ^ 2 / (2 * a) - |f N x - c| = (a - |f N x - c|) ^ 2 / (2 * a) := by
        field_simp; rw [← sq_abs (f N x - c)]; ring
      rw [this]; positivity
    calc |∫ x, (f N x - c) ∂π N| ≤ ∫ x, |f N x - c| ∂π N := abs_integral_le_integral_abs
      _ ≤ ∫ x, (a / 2 + (f N x - c) ^ 2 / (2 * a)) ∂π N :=
        integral_mono ((hint N).sub (integrable_const c)).abs
          ((integrable_const _).add ((hint2 N).div_const _)) hpt
      _ = _ := by
        rw [integral_add (integrable_const _) ((hint2 N).div_const _), integral_const,
          integral_div]
        simp
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 2))] with N hN
  rw [Real.dist_eq]
  refine (key N ε hε).trans_lt ?_
  have : (∫ x, (f N x - c) ^ 2 ∂π N) / (2 * ε) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

theorem gnhier_poly {Θ Ω₁ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁] {ρ : ℕ → Measure Θ}
    [∀ N, IsProbabilityMeasure (ρ N)] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {X : ℕ → Θ → Fin V → Mat d × Mat d} {Y : Ω₁ → Fin V → Mat d × Mat d}
    (hX : ∀ N, AEMeasurable (X N) (ρ N)) (hY : AEMeasurable Y P₁)
    (hweak : ∀ g : (Fin V → Mat d × Mat d) →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ p, g (X N p) ∂ρ N) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁)))
    (g : (Fin V → Mat d × Mat d) → ℝ) (hg : Continuous g) (Cg q : ℝ)
    (hgq : ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q))
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop,
      ∫⁻ p, ENNReal.ofReal (‖X N p‖ ^ (max q 0 + 1)) ∂ρ N ≤ ENNReal.ofReal C) :
    (∀ᶠ N in atTop, Integrable (fun p ↦ g (X N p)) (ρ N)) ∧ Integrable (fun ω ↦ g (Y ω)) P₁ ∧
      Tendsto (fun N ↦ ∫ p, g (X N p) ∂ρ N) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁)) := by
  have : ∀ N, IsProbabilityMeasure ((ρ N).map (X N)) := fun N ↦ (Measure.isProbabilityMeasure_map_iff (hX N)).2 inferInstance
  have : IsProbabilityMeasure (P₁.map Y) := (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  have hw : ∀ g : (Fin V → Mat d × Mat d) →ᵇ ℝ, Tendsto (fun N ↦ ∫ x, g x ∂(ρ N).map (X N)) atTop
      (𝓝 (∫ x, g x ∂P₁.map Y)) := fun g ↦ by
    simp only [integral_map (hX _) g.continuous.aestronglyMeasurable,
      integral_map hY g.continuous.aestronglyMeasurable]
    exact hweak g
  obtain ⟨C, hC⟩ := hmom
  obtain ⟨h1, h2, h3⟩ := cvlaw_polyGrowth_of_weak (fun N ↦ (ρ N).map (X N)) (P₁.map Y) hw g hg Cg q
    hgq ⟨C, by
      filter_upwards [hC] with N hN
      exact (lintegral_map' (f := fun x : Fin V → Mat d × Mat d ↦ ENNReal.ofReal (‖x‖ ^ (max q 0 + 1)))
        (ENNReal.measurable_ofReal.comp
          (continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)).measurable).aemeasurable
        (hX N)).trans_le hN⟩
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1] with N hN
    exact (integrable_map_measure hg.aestronglyMeasurable (hX N)).1 hN
  · exact (integrable_map_measure hg.aestronglyMeasurable hY).1 h2
  · simpa only [integral_map (hX _) hg.aestronglyMeasurable, integral_map hY hg.aestronglyMeasurable]
      using h3

theorem gnhier_weak {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSpace Ω] [Countable ι]
    [MeasurableSingletonClass ι] {π : ℕ → Measure ι} {P : ℕ → Measure Ω}
    [∀ N, IsProbabilityMeasure (π N)] [∀ N, IsProbabilityMeasure (P N)]
    {X : ℕ → ι × Ω → Fin V → Mat d × Mat d} (hX : ∀ N, AEMeasurable (X N) ((π N).prod (P N)))
    (g : (Fin V → Mat d × Mat d) →ᵇ ℝ) {c : ℝ}
    (h : Tendsto (fun N ↦ ∫ q, (∫ ω, g (X N (q, ω)) ∂P N - c) ^ 2 ∂π N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ p, g (X N p) ∂(π N).prod (P N)) atTop (𝓝 c) := by
  have hint : ∀ N, Integrable (fun p ↦ g (X N p)) ((π N).prod (P N)) := fun N ↦
    Integrable.of_bound (g.continuous.measurable.comp_aemeasurable (hX N)).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun p ↦ g.norm_coe_le_norm _)
  have hF : ∀ N, ∫ p, g (X N p) ∂(π N).prod (P N) = ∫ q, ∫ ω, g (X N (q, ω)) ∂P N ∂π N :=
    fun N ↦ integral_prod _ (hint N)
  simp only [hF]
  refine gnhier_tendsto_integral_of_sq (B := ‖g‖) (fun N ↦ measurable_of_countable _) (fun N q ↦ gnhier_abs_integral_bcf g _) h

theorem gnhier_aemeasurable_Y {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    {Z : Ω₁ → Fin V → Mat d} (hZ : AEMeasurable Z P₁) (lam : Fin V → ℝ) :
    AEMeasurable (fun ω v ↦ (Z ω v, Real.exp (-lam v) • ((Z ω v).transpose * Z ω v))) P₁ := by
  have hv : ∀ v, Continuous fun B : Fin V → Mat d ↦ (B v).transpose * B v := fun v ↦
    (continuous_apply v).matrix_transpose.matrix_mul (continuous_apply v)
  have hc : Continuous fun B : Fin V → Mat d ↦ fun v ↦ (B v, Real.exp (-lam v) •
      ((B v).transpose * B v)) :=
    continuous_pi fun v ↦ (continuous_apply v).prodMk
      (Continuous.const_smul (g := fun B : Fin V → Mat d ↦ (B v).transpose * B v) (hv v)
        (Real.exp (-lam v)))
  exact hc.measurable.comp_aemeasurable hZ

end

end IntermittentField
