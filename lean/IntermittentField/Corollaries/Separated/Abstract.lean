module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import IntermittentField.Limits.Convergence.PolyGrowth
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Weak convergence from an `L²` clause on a dominating measure

If `β ≤ 25 μ` are probability measures on a countable discrete space and the conditional expectations
`G(q) = ∫ g(X(q, ω)) dP` satisfy `∫ (G - c)² dμ → 0`, then `∫ g(X) d(β ⊗ P) → c`
(`06:127`: `|E[Φ | 𝒜] - ḡ| ≤ 9 E|Φ - ḡ|`, here with `25`). -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace IntermittentField.Corollaries.Separated

variable {Q Ω E : Type*} [MeasurableSpace Q] [Countable Q] [MeasurableSingletonClass Q]
  [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The `L¹` bound for the average of `g ∘ X` against `β`, from the `L²` norm against `μ`. -/
theorem sep_abs_sub_le (μ β : Measure Q) (P : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure β] [IsProbabilityMeasure P] (hβ : β ≤ (25 : ℝ≥0∞) • μ) (X : Q × Ω → E)
    (hX : AEMeasurable X (μ.prod P)) (g : E →ᵇ ℝ) (c : ℝ) :
    |∫ z, g (X z) ∂β.prod P - c| ≤
      25 * Real.sqrt (∫ q, (∫ ω, g (X (q, ω)) ∂P - c) ^ 2 ∂μ) := by
  have hXβ : AEMeasurable X (β.prod P) := by
    have : β.prod P ≤ (25 : ℝ≥0∞) • μ.prod P := by
      rw [← Measure.prod_smul_left]; exact Measure.prod_mono hβ le_rfl
    exact (hX.smul_measure (25 : ℝ≥0∞)).mono_measure this
  have hgm : AEMeasurable (fun z ↦ g (X z)) (β.prod P) := g.continuous.measurable.comp_aemeasurable hXβ
  have hint : Integrable (fun z ↦ g (X z)) (β.prod P) :=
    Integrable.of_bound hgm.aestronglyMeasurable ‖g‖ (ae_of_all _ fun z ↦ g.norm_coe_le_norm _)
  set G : Q → ℝ := fun q ↦ ∫ ω, g (X (q, ω)) ∂P with hG
  have hGb : ∀ q, |G q| ≤ ‖g‖ := fun q ↦ by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω ↦ g (X (q, ω))) (C := ‖g‖)
      (ae_of_all _ fun ω ↦ g.norm_coe_le_norm _)
    simpa using this
  set F : Q → ℝ := fun q ↦ G q - c with hF
  have hFm : Measurable F := measurable_of_countable F
  have hFb : ∀ q, ‖F q‖ ≤ ‖g‖ + |c| := fun q ↦ by
    rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith [hGb q])
  have hFi : ∀ ν : Measure Q, IsFiniteMeasure ν → Integrable F ν := fun ν _ ↦
    Integrable.of_bound hFm.aestronglyMeasurable (‖g‖ + |c|) (ae_of_all _ hFb)
  have hGi : Integrable G β := Integrable.of_bound (measurable_of_countable G).aestronglyMeasurable
    ‖g‖ (ae_of_all _ fun q ↦ by simpa using hGb q)
  have h1 : ∫ z, g (X z) ∂β.prod P - c = ∫ q, F q ∂β := by
    rw [integral_prod _ hint, hF, integral_sub hGi (integrable_const c)]
    simp [hG]
  have : IsFiniteMeasure ((25 : ℝ≥0∞) • μ) :=
    ⟨by rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofNat_lt_top⟩
  have hFabs : Integrable (fun q ↦ |F q|) μ := (hFi μ inferInstance).abs
  have h2 : ∫ q, |F q| ∂μ ≤ Real.sqrt (∫ q, F q ^ 2 ∂μ) := by
    have hj := (convexOn_pow 2).map_integral_le (μ := μ) (f := fun q ↦ |F q|)
      (continuousOn_pow 2) isClosed_Ici (ae_of_all _ fun q ↦ abs_nonneg (F q)) hFabs
      (by refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
            ((‖g‖ + |c|) ^ 2) (ae_of_all _ fun q ↦ ?_)
          simp only [Function.comp, Real.norm_eq_abs, abs_pow, abs_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hFb q) 2)
    simp only [sq_abs] at hj
    exact (le_abs_self _).trans (Real.abs_le_sqrt hj)
  calc |∫ z, g (X z) ∂β.prod P - c| = |∫ q, F q ∂β| := by rw [h1]
    _ ≤ ∫ q, |F q| ∂β := abs_integral_le_integral_abs
    _ ≤ ∫ q, |F q| ∂((25 : ℝ≥0∞) • μ) :=
        integral_mono_measure hβ (ae_of_all _ fun q ↦ abs_nonneg _) (hFi _ inferInstance).abs
    _ = 25 * ∫ q, |F q| ∂μ := by simp [integral_smul_measure]
    _ ≤ 25 * Real.sqrt (∫ q, F q ^ 2 ∂μ) := by gcongr

/-- If `β_N ≤ 25 μ_N` and the `L²` norms of `G_N - c` against `μ_N` tend to `0`, then
`∫ g(X_N) d(β_N ⊗ P_N) → c`. -/
theorem sep_tendsto_of_L2 (μ β : ℕ → Measure Q) (P : ℕ → Measure Ω) [∀ N, IsProbabilityMeasure (μ N)]
    [∀ N, IsProbabilityMeasure (β N)] [∀ N, IsProbabilityMeasure (P N)]
    (hβ : ∀ N, β N ≤ (25 : ℝ≥0∞) • μ N) (X : ℕ → Q × Ω → E)
    (hX : ∀ N, AEMeasurable (X N) ((μ N).prod (P N))) (g : E →ᵇ ℝ) (c : ℝ)
    (hL2 : Tendsto (fun N ↦ ∫ q, (∫ ω, g (X N (q, ω)) ∂P N - c) ^ 2 ∂μ N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ z, g (X N z) ∂(β N).prod (P N)) atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_) (by
    simpa using (hL2.sqrt.const_mul 25 : Tendsto _ _ (𝓝 (25 * Real.sqrt 0))))
  exact sep_abs_sub_le (μ N) (β N) (P N) (hβ N) (X N) (hX N) g c

omit [Countable Q] [MeasurableSingletonClass Q] in
/-- A property holding almost everywhere holds at every atom. -/
theorem sep_ae_atom {μ : Measure Q} {A : Q → Prop} (h : ∀ᵐ q ∂μ, A q) {q : Q} (hq : μ {q} ≠ 0) :
    A q := by
  by_contra hA
  exact hq (measure_mono_null (fun x hx ↦ by rw [Set.mem_singleton_iff.1 hx]; exact hA)
    (ae_iff.1 h))

omit [Countable Q] [MeasurableSingletonClass Q] in
/-- The section of an a.e. measurable function on a product at an atom of the first factor. -/
theorem sep_fiber_aemeasurable {γ : Type*} [MeasurableSpace γ] {μ : Measure Q} {ν : Measure Ω}
    [IsFiniteMeasure μ] [SFinite ν] {f : Q × Ω → γ} (hf : AEMeasurable f (μ.prod ν)) {q : Q} (hq : μ {q} ≠ 0) :
    AEMeasurable (fun ω ↦ f (q, ω)) ν := by
  have hι : Measurable fun ω : Ω ↦ (q, ω) := measurable_prodMk_left
  have hle : Measure.map (fun ω : Ω ↦ (q, ω)) ν ≤ (μ {q})⁻¹ • μ.prod ν := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.map_apply hι hs, Measure.smul_apply, smul_eq_mul]
    have hA : μ {q} * ν ((fun ω : Ω ↦ (q, ω)) ⁻¹' s) ≤ μ.prod ν s := by
      rw [← Measure.prod_prod]
      refine measure_mono fun z hz ↦ ?_
      obtain ⟨h1, h2⟩ := hz
      have : z = (q, z.2) := Prod.ext (Set.mem_singleton_iff.1 h1) rfl
      rw [this]; exact h2
    calc ν ((fun ω : Ω ↦ (q, ω)) ⁻¹' s)
        = (μ {q})⁻¹ * (μ {q} * ν ((fun ω : Ω ↦ (q, ω)) ⁻¹' s)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hq (measure_ne_top _ _), one_mul]
      _ ≤ (μ {q})⁻¹ * μ.prod ν s := by gcongr
  exact (hf.mono_ac (Measure.absolutelyContinuous_of_le_smul hle)).comp_aemeasurable hι.aemeasurable

section Poly

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [Countable Q] [MeasurableSingletonClass Q] in
/-- Polynomially growing functionals: weak convergence of `(β_N ⊗ P_N)`-laws of `X_N` to `ν`, and a bounded
moment of order `max q 0 + 1` against the `μ_N ⊗ P_N` (`β_N ≤ 25 μ_N`), give the convergence of `∫ g(X_N)`. -/
theorem sep_poly (μ β : ℕ → Measure Q) (P : ℕ → Measure Ω) [∀ N, IsProbabilityMeasure (μ N)]
    [∀ N, IsProbabilityMeasure (β N)] [∀ N, IsProbabilityMeasure (P N)]
    (hβ : ∀ N, β N ≤ (25 : ℝ≥0∞) • μ N) (X : ℕ → Q × Ω → F)
    (hX : ∀ N, AEMeasurable (X N) ((μ N).prod (P N))) (ν : Measure F) [IsProbabilityMeasure ν]
    (hbd : ∀ g : F →ᵇ ℝ, Tendsto (fun N ↦ ∫ z, g (X N z) ∂(β N).prod (P N)) atTop
      (𝓝 (∫ x, g x ∂ν)))
    (g : F → ℝ) (hg : Continuous g) (Cg q : ℝ) (hgq : ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q))
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ z, ENNReal.ofReal (‖X N z‖ ^ (max q 0 + 1))
      ∂(μ N).prod (P N) ≤ ENNReal.ofReal C) :
    (∀ᶠ N in atTop, Integrable (fun z ↦ g (X N z)) ((β N).prod (P N))) ∧ Integrable g ν ∧
      Tendsto (fun N ↦ ∫ z, g (X N z) ∂(β N).prod (P N)) atTop (𝓝 (∫ x, g x ∂ν)) := by
  have hprod : ∀ N, (β N).prod (P N) ≤ (25 : ℝ≥0∞) • (μ N).prod (P N) := fun N ↦ by
    rw [← Measure.prod_smul_left]; exact Measure.prod_mono (hβ N) le_rfl
  have hXβ : ∀ N, AEMeasurable (X N) ((β N).prod (P N)) := fun N ↦
    ((hX N).smul_measure _).mono_measure (hprod N)
  have : ∀ N, IsProbabilityMeasure (((β N).prod (P N)).map (X N)) := fun N ↦
    (Measure.isProbabilityMeasure_map_iff (hXβ N)).2 inferInstance
  have hmap : ∀ (N : ℕ) (f : F → ℝ), Continuous f →
      ∫ x, f x ∂((β N).prod (P N)).map (X N) = ∫ z, f (X N z) ∂(β N).prod (P N) :=
    fun N f hf ↦ integral_map (hXβ N) hf.aestronglyMeasurable
  obtain ⟨C, hC⟩ := hmom
  have hmom' : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (max q 0 + 1))
      ∂((β N).prod (P N)).map (X N) ≤ ENNReal.ofReal C := by
    refine ⟨25 * C, ?_⟩
    filter_upwards [hC] with N hN
    have hcont : Continuous fun x : F ↦ ‖x‖ ^ (max q 0 + 1) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)
    rw [lintegral_map' (f := fun x : F ↦ ENNReal.ofReal (‖x‖ ^ (max q 0 + 1)))
      (ENNReal.measurable_ofReal.comp hcont.measurable).aemeasurable (hXβ N)]
    calc ∫⁻ z, ENNReal.ofReal (‖X N z‖ ^ (max q 0 + 1)) ∂(β N).prod (P N)
        ≤ ∫⁻ z, ENNReal.ofReal (‖X N z‖ ^ (max q 0 + 1)) ∂((25 : ℝ≥0∞) • (μ N).prod (P N)) :=
          lintegral_mono' (hprod N) le_rfl
      _ = 25 * ∫⁻ z, ENNReal.ofReal (‖X N z‖ ^ (max q 0 + 1)) ∂(μ N).prod (P N) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ 25 * ENNReal.ofReal C := by gcongr
      _ = ENNReal.ofReal (25 * C) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  obtain ⟨hI, hIν, hT⟩ := cvlaw_polyGrowth_of_weak (fun N ↦ ((β N).prod (P N)).map (X N)) ν
    (fun f ↦ by simpa only [hmap _ f f.continuous] using hbd f) g hg Cg q hgq hmom'
  refine ⟨?_, hIν, ?_⟩
  · filter_upwards [hI] with N hN
    exact (integrable_map_measure hg.aestronglyMeasurable (hXβ N)).1 hN
  · simpa only [hmap _ g hg] using hT

end Poly

end IntermittentField.Corollaries.Separated
