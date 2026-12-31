module

public import IntermittentField.Genealogy.Translated.Close
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-! # Conditional `L²` convergence and its consequences (`06:104`)

From `E (E[g(B N) | U] - c)² → 0` and the `L¹` closeness of `A N` and `B N` we get
`E (E[g(A N) | U] - c)² → 0` (`gncells_cond_l2`), and hence `E g(A N) → c` (`gncells_tendsto_of_cond`). -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace IntermittentField

/-- Jensen for a probability measure: `(∫ h)² ≤ ∫ h²` for bounded `h`. -/
theorem gncells_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {h : Ω → ℝ} (hm : AEStronglyMeasurable h ν) {B : ℝ} (hB : ∀ ω, |h ω| ≤ B) :
    (∫ ω, h ω ∂ν) ^ 2 ≤ ∫ ω, h ω ^ 2 ∂ν := by
  have hh : MemLp h 2 ν := MemLp.of_bound hm B (Eventually.of_forall fun ω ↦ by simpa using hB ω)
  have := ProbabilityTheory.variance_nonneg h ν
  rw [ProbabilityTheory.variance_eq_sub hh] at this
  simpa [Pi.pow_apply] using this

variable {α Ω E : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The inner integral of a bounded function of `(u, ω)` is bounded and a.e. strongly measurable in `u`. -/
private theorem gncells_inner_bound {μ : Measure α} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α × Ω → ℝ} (hf : AEStronglyMeasurable f (μ.prod ν)) {B : ℝ} (hB : ∀ p, |f p| ≤ B) :
    AEStronglyMeasurable (fun u ↦ ∫ ω, f (u, ω) ∂ν) μ ∧ ∀ u, |∫ ω, f (u, ω) ∂ν| ≤ B :=
  ⟨hf.integral_prod_right', fun u ↦ by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun ω ↦ f (u, ω)) (C := B)
      (Eventually.of_forall fun ω ↦ by simpa using hB (u, ω))
    simpa using this⟩

/-- **Conditional `L²` convergence is stable under `L¹`-small perturbations.** -/
theorem gncells_cond_l2 (μ : ℕ → Measure α) (Pm : ℕ → Measure Ω) [∀ N, IsProbabilityMeasure (μ N)]
    [∀ N, IsProbabilityMeasure (Pm N)] (A B : ℕ → α × Ω → E)
    (hA : ∀ N, AEMeasurable (A N) ((μ N).prod (Pm N))) (hB : ∀ N, AEMeasurable (B N) ((μ N).prod (Pm N)))
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ p, ENNReal.ofReal ‖A N p‖ ∂(μ N).prod (Pm N) ≤ ENNReal.ofReal C)
    (hclose : Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal ‖A N p - B N p‖ ∂(μ N).prod (Pm N)) atTop (𝓝 0))
    (g : E →ᵇ ℝ) (c : ℝ)
    (hB2 : Tendsto (fun N ↦ ∫ u, (∫ ω, g (B N (u, ω)) ∂Pm N - c) ^ 2 ∂μ N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ u, (∫ ω, g (A N (u, ω)) ∂Pm N - c) ^ 2 ∂μ N) atTop (𝓝 0) := by
  have hgm : Measurable g := g.continuous.measurable
  set G : ℝ := ‖g‖ with hG
  have hg : ∀ x, |g x| ≤ G := fun x ↦ by simpa using g.norm_coe_le_norm x
  have hl2 := gncells_l2_close (fun N ↦ (μ N).prod (Pm N)) A B (fun N ↦ (hA N).norm)
    (fun N ↦ ((hA N).sub (hB N)).norm) hmom hclose g
  have hT1 : Tendsto (fun N ↦ ∫ p, (g (A N p) - g (B N p)) ^ 2 ∂(μ N).prod (Pm N)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl2
    rw [ENNReal.toReal_zero] at this
    refine this.congr fun N ↦ ?_
    simp only [Function.comp_apply]
    exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p ↦ sq_nonneg _)
      (f := fun p ↦ (g (A N p) - g (B N p)) ^ 2)
      (((hgm.comp_aemeasurable (hA N)).sub (hgm.comp_aemeasurable (hB N))).pow_const 2).aestronglyMeasurable).symm
  have key : ∀ N, ∫ u, (∫ ω, g (A N (u, ω)) ∂Pm N - c) ^ 2 ∂μ N ≤
      2 * ∫ p, (g (A N p) - g (B N p)) ^ 2 ∂(μ N).prod (Pm N) +
        2 * ∫ u, (∫ ω, g (B N (u, ω)) ∂Pm N - c) ^ 2 ∂μ N := fun N ↦ by
    set P := (μ N).prod (Pm N) with hP
    set gA : α × Ω → ℝ := fun p ↦ g (A N p) with hgA
    set gB : α × Ω → ℝ := fun p ↦ g (B N p) with hgB
    have hmA : AEMeasurable gA P := hgm.comp_aemeasurable (hA N)
    have hmB : AEMeasurable gB P := hgm.comp_aemeasurable (hB N)
    obtain ⟨hamA, -⟩ := gncells_inner_bound hmA.aestronglyMeasurable (B := G) (fun p ↦ hg _)
    obtain ⟨hamB, hbB'⟩ := gncells_inner_bound hmB.aestronglyMeasurable (B := G) (fun p ↦ hg _)
    set a : α → ℝ := fun u ↦ ∫ ω, gA (u, ω) ∂Pm N with ha
    set b : α → ℝ := fun u ↦ ∫ ω, gB (u, ω) ∂Pm N with hb
    have hDint : Integrable (fun p ↦ (gA p - gB p) ^ 2) P :=
      Integrable.of_bound ((hmA.sub hmB).pow_const 2).aestronglyMeasurable (4 * G ^ 2)
        (Eventually.of_forall fun p ↦ by
          have h1 := hg (A N p); have h2 := hg (B N p)
          rw [abs_le] at h1 h2
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith)
    set φ : α → ℝ := fun u ↦ ∫ ω, (gA (u, ω) - gB (u, ω)) ^ 2 ∂Pm N with hφ
    have hφint : Integrable φ (μ N) := hDint.integral_prod_left
    have hφeq : ∫ u, φ u ∂μ N = ∫ p, (gA p - gB p) ^ 2 ∂P := (integral_prod _ hDint).symm
    have hJ : ∀ᵐ u ∂μ N, (a u - b u) ^ 2 ≤ φ u := by
      filter_upwards [hmA.aestronglyMeasurable.prodMk_left, hmB.aestronglyMeasurable.prodMk_left]
        with u hu1 hu2
      have hi1 : Integrable (fun ω ↦ gA (u, ω)) (Pm N) :=
        Integrable.of_bound hu1 G (Eventually.of_forall fun ω ↦ by simpa using hg (A N (u, ω)))
      have hi2 : Integrable (fun ω ↦ gB (u, ω)) (Pm N) :=
        Integrable.of_bound hu2 G (Eventually.of_forall fun ω ↦ by simpa using hg (B N (u, ω)))
      have e : a u - b u = ∫ ω, (gA (u, ω) - gB (u, ω)) ∂Pm N := (integral_sub hi1 hi2).symm
      rw [e]
      refine gncells_sq_integral_le (hu1.sub hu2) (B := 2 * G) fun ω ↦ ?_
      have h1 := hg (A N (u, ω)); have h2 := hg (B N (u, ω))
      rw [abs_le] at h1 h2 ⊢
      constructor <;> simp only [hgA, hgB] <;> linarith
    have hbc : Integrable (fun u ↦ (b u - c) ^ 2) (μ N) :=
      Integrable.of_bound ((hamB.aemeasurable.sub aemeasurable_const).pow_const 2).aestronglyMeasurable
        ((G + |c|) ^ 2) (Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (b u - c)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hbB' u) le_rfl)) 2)
    calc ∫ u, (a u - c) ^ 2 ∂μ N ≤ ∫ u, (2 * φ u + 2 * (b u - c) ^ 2) ∂μ N := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun u ↦ sq_nonneg _)
            ((hφint.const_mul 2).add (hbc.const_mul 2)) ?_
          filter_upwards [hJ] with u hu
          nlinarith [sq_nonneg (a u - b u - (b u - c))]
      _ = _ := by
          rw [integral_add (hφint.const_mul 2) (hbc.const_mul 2), integral_const_mul, integral_const_mul, hφeq]
  refine squeeze_zero (fun N ↦ integral_nonneg fun u ↦ sq_nonneg _) key ?_
  simpa using (hT1.const_mul 2).add (hB2.const_mul 2)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The conditional `L²` convergence implies convergence of the expectations. -/
theorem gncells_tendsto_of_cond (μ : ℕ → Measure α) (Pm : ℕ → Measure Ω) [∀ N, IsProbabilityMeasure (μ N)]
    [∀ N, IsProbabilityMeasure (Pm N)] (A : ℕ → α × Ω → E)
    (hA : ∀ N, AEMeasurable (A N) ((μ N).prod (Pm N))) (g : E →ᵇ ℝ) (c : ℝ)
    (h : Tendsto (fun N ↦ ∫ u, (∫ ω, g (A N (u, ω)) ∂Pm N - c) ^ 2 ∂μ N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ p, g (A N p) ∂(μ N).prod (Pm N)) atTop (𝓝 c) := by
  have hgm : Measurable g := g.continuous.measurable
  have hg : ∀ x, |g x| ≤ ‖g‖ := fun x ↦ by simpa using g.norm_coe_le_norm x
  have h1 : Tendsto (fun N ↦ (∫ p, g (A N p) ∂(μ N).prod (Pm N) - c) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun N ↦ sq_nonneg _) (fun N ↦ ?_) h
    have hm : AEStronglyMeasurable (fun p ↦ g (A N p)) ((μ N).prod (Pm N)) :=
      (hgm.comp_aemeasurable (hA N)).aestronglyMeasurable
    obtain ⟨ham, hb⟩ := gncells_inner_bound hm (B := ‖g‖) (fun p ↦ hg _)
    have hint : Integrable (fun p ↦ g (A N p)) ((μ N).prod (Pm N)) :=
      Integrable.of_bound hm ‖g‖ (Eventually.of_forall fun p ↦ by simpa using hg (A N p))
    have hai : Integrable (fun u ↦ ∫ ω, g (A N (u, ω)) ∂Pm N) (μ N) :=
      Integrable.of_bound ham ‖g‖ (Eventually.of_forall fun u ↦ by simpa using hb u)
    have e : ∫ p, g (A N p) ∂(μ N).prod (Pm N) - c = ∫ u, (∫ ω, g (A N (u, ω)) ∂Pm N - c) ∂μ N := by
      rw [integral_sub hai (integrable_const c), integral_const, integral_prod _ hint]; simp
    rw [e]
    refine gncells_sq_integral_le (ham.sub aestronglyMeasurable_const) (B := ‖g‖ + |c|) fun u ↦ ?_
    exact (abs_sub _ _).trans (add_le_add (hb u) le_rfl)
  have h2 : Tendsto (fun N ↦ |∫ p, g (A N p) ∂(μ N).prod (Pm N) - c|) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
  exact tendsto_sub_nhds_zero_iff.1 (tendsto_zero_iff_abs_tendsto_zero _ |>.2 h2)

end IntermittentField
