module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Basic
import QuenchedIntermittency.Flat.AN.Gaussian.Support
import QuenchedIntermittency.Gauss.Null.Null
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Translated Gaussian fields and zero sets

Source: the proof of Proposition 10.6(a), `sections/10-typical.tex:121`. Let `μ` be a centred Gaussian law
on a separable Banach space and `f` continuous,
analytic along every line and nonzero at a sum of two points of the support of `μ`. Then `f(r + ·)` is
nonzero `μ`-almost everywhere for every `r` with `-r` in the support. The paper uses that the support is a
linear space. Here the shifts are made one at a time on the null sets: each costs an independent copy of
the field, and by rotation invariance two copies are a multiple of one. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open QuenchedIntermittency

namespace ScalarMultifractal.Constancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

/-- Lemma 9.4 of *Quenched intermittency* along an affine map. -/
private theorem ae_affine (hμ : ∫ x, x ∂μ = 0) {f : E → ℝ} (hf : Continuous f)
    (hl : ∀ x v : E, AnalyticOnNhd ℝ (fun t : ℝ ↦ f (x + t • v)) univ)
    (c : E) (t : ℝ) {b : E} (hb : b ∈ μ.support) (h : f (c + t • b) ≠ 0) :
    ∀ᵐ a ∂μ, f (c + t • a) ≠ 0 := by
  have h' := Gauss.qigaussB_null μ hμ (fun a ↦ f (c + t • a))
    (hf.comp (by fun_prop)) (fun x v ↦ ?_) b hb h
  · simpa [ae_iff] using h'
  · simpa only [smul_add, add_assoc, smul_comm t] using hl (c + t • x) (t • v)

/-- Two independent copies, with the weights `sin θ` and `cos θ`, have the law of one. -/
private theorem ae_of_rotation (hμ : ∫ x, x ∂μ = 0) {f : E → ℝ} (hf : Continuous f) (θ : ℝ)
    (h : ∀ᵐ u ∂μ, ∀ᵐ a ∂μ, f (Real.sin θ • u + Real.cos θ • a) ≠ 0) : ∀ᵐ a ∂μ, f a ≠ 0 := by
  have hr := IsGaussian.map_rotation_eq_self (μ := μ) (by simpa using hμ) (-θ)
  have hc : Continuous (ContinuousLinearMap.rotation (-θ) : E × E →L[ℝ] _) :=
    ContinuousLinearMap.continuous _
  have hm : MeasurableSet {p : E × E | f p.2 ≠ 0} :=
    (isOpen_ne_fun (hf.comp continuous_snd) continuous_const).measurableSet
  have hp : ∀ᵐ p ∂μ.prod μ, f p.2 ≠ 0 := by
    rw [← hr, ae_map_iff hc.measurable.aemeasurable hm]
    refine (Measure.ae_prod_iff_ae_ae (hc.measurable hm)).2 ?_
    simpa [ContinuousLinearMap.rotation_apply] using h
  have hs := (measurePreserving_snd (μ := μ) (ν := μ)).map_eq
  rw [← hs]
  exact (ae_map_iff measurable_snd.aemeasurable
    (isOpen_ne_fun hf continuous_const).measurableSet).2 hp

/-- A shift by the negative of a point of the support. -/
private theorem ae_shift (hμ : ∫ x, x ∂μ = 0) {f : E → ℝ} (hf : Continuous f)
    (hl : ∀ x v : E, AnalyticOnNhd ℝ (fun t : ℝ ↦ f (x + t • v)) univ)
    {c b : E} (hb : -b ∈ μ.support) (h : ∃ t : ℝ, ∀ᵐ u ∂μ, f (c + t • u) ≠ 0) :
    ∃ t : ℝ, ∀ᵐ u ∂μ, f (c + b + t • u) ≠ 0 := by
  obtain ⟨t, ht⟩ := h
  have h0 : √(1 + t ^ 2) ≠ 0 := by positivity
  refine ⟨√(1 + t ^ 2), ae_of_rotation (f := fun a ↦ f (c + b + √(1 + t ^ 2) • a)) hμ
    (hf.comp (by fun_prop)) (Real.arctan t) ?_⟩
  filter_upwards [ht] with u hu
  filter_upwards [ae_affine hμ hf hl (c + b + t • u) 1 hb (by convert hu using 2; module)] with a ha
  rw [Real.sin_arctan, Real.cos_arctan, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h0,
    mul_div_cancel₀ _ h0, ← add_assoc]
  exact ha

/-- **Shifted Gaussian laws.** A continuous function, analytic along lines, which is nonzero at a sum of two points of the
support of a centred Gaussian law is almost surely nonzero on the translate of the law by `r`, if `-r`
is in the support. -/
theorem ae_add_ne_zero_of_gaussian (hμ : ∫ x, x ∂μ = 0) {f : E → ℝ} (hf : Continuous f)
    (hl : ∀ x v : E, AnalyticOnNhd ℝ (fun t : ℝ ↦ f (x + t • v)) univ)
    {x y r : E} (hx : x ∈ μ.support) (hy : y ∈ μ.support) (hr : -r ∈ μ.support)
    (h : f (x + y) ≠ 0) : ∀ᵐ a ∂μ, f (r + a) ≠ 0 := by
  have h₁ := ae_shift hμ hf hl (b := -x) (by simpa using hx) (c := x + y) ⟨0, by simpa using h⟩
  have h₂ := ae_shift hμ hf hl hr (ae_shift hμ hf hl (b := -y) (by simpa using hy) h₁)
  rw [show x + y + -x + -y + r = r by abel] at h₂
  obtain ⟨T, hT⟩ := h₂
  obtain ⟨u, hu, hus⟩ := (hT.and Measure.support_mem_ae).exists
  have hline := hl r u
  -- a parameter in `(0, 1)` at which `f` does not vanish on the line through `r` and `r + u`
  obtain ⟨t, ht, hft⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, f (r + t • u) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hz : (fun t : ℝ ↦ f (r + t • u)) =ᶠ[𝓝 (1 / 2)] 0 := by
      filter_upwards [Ioo_mem_nhds (a := (0 : ℝ)) (b := 1) (by norm_num) (by norm_num)] with t ht
      exact hcon t ht
    exact hu (hline.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hz
      (mem_univ T))
  refine ae_of_rotation (f := fun a ↦ f (r + a)) hμ
    (hf.comp (by fun_prop)) (Real.arcsin t) ?_
  rw [Real.sin_arcsin (by linarith [ht.1]) ht.2.le]
  filter_upwards [ae_affine hμ hf hl r t hus hft] with a ha
  simpa only [add_assoc] using ae_affine hμ hf hl (r + t • a) (Real.cos (Real.arcsin t))
    (qianG_zero_mem_support μ hμ) (by simpa using ha)

end ScalarMultifractal.Constancy
