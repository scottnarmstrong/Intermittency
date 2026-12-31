module

public import IntermittentField.Corollaries.Moments.Poly

/-! # Moment limits from polynomial-growth limits (`06:131`)

If the expectations of continuous functions of polynomial growth of `X N` converge to those of `Y`
(as in clause 3 of Corollaries 3.7(a), (b)), then the iterated lower integrals of `momP` and
`momQ` converge to `ofReal` of the limit integrals. -/

public section

open MeasureTheory Homogenization Filter Topology
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField.Corollaries.Moments

variable {A B Ω : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω] {d k : ℕ}

/-- The limit of `∫⁻ ∫⁻ ofReal (g ∘ X N)` for a nonnegative continuous `g` of polynomial growth. -/
theorem tendsto_lintegral_of_poly (μ : ℕ → Measure A) (ν : ℕ → Measure B)
    [∀ N, SFinite (μ N)] [∀ N, SFinite (ν N)] (P : Measure Ω)
    (X : ℕ → A × B → Fin k → Mat d × Mat d) (Y : Ω → Fin k → Mat d × Mat d)
    (hpoly : ∀ g : (Fin k → Mat d × Mat d) → ℝ, Continuous g →
      (∃ Cg s : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ s)) →
      (∀ᶠ N in atTop, Integrable (fun p ↦ g (X N p)) ((μ N).prod (ν N))) ∧
        Integrable (fun ω ↦ g (Y ω)) P ∧
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (ν N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P)))
    {g : (Fin k → Mat d × Mat d) → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hc : Continuous g)
    (hgr : ∃ Cg s : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ s)) :
    Tendsto (fun N ↦ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (g (X N (u, ω))) ∂ν N ∂μ N) atTop
      (𝓝 (ENNReal.ofReal (∫ ω, g (Y ω) ∂P))) := by
  obtain ⟨hi, -, ht⟩ := hpoly g hc hgr
  refine ((ENNReal.tendsto_ofReal ht).congr' ?_)
  filter_upwards [hi] with N hN
  rw [ofReal_integral_eq_lintegral_ofReal hN (Filter.Eventually.of_forall fun p ↦ hg0 _),
    lintegral_prod _ hN.aemeasurable.ennreal_ofReal]

private theorem ofReal_max_zero (a : ℝ) : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · simp [h]
  · rw [max_eq_left h]

/-- Both moment limits of the corollary, in terms of the limit family `Y`. -/
theorem tendsto_moments_of_poly (μ : ℕ → Measure A) (ν : ℕ → Measure B)
    [∀ N, SFinite (μ N)] [∀ N, SFinite (ν N)] (P : Measure Ω)
    (X : ℕ → A × B → Fin k → Mat d × Mat d) (Y : Ω → Fin k → Mat d × Mat d)
    (hpoly : ∀ g : (Fin k → Mat d × Mat d) → ℝ, Continuous g →
      (∃ Cg s : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ s)) →
      (∀ᶠ N in atTop, Integrable (fun p ↦ g (X N p)) ((μ N).prod (ν N))) ∧
        Integrable (fun ω ↦ g (Y ω)) P ∧
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (ν N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P)))
    (e : Vec d) (p q : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    Tendsto (fun N ↦ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (∏ i,
        Book.Ch02.vecNorm (matVecMul (X N (u, ω) i).1 e) ^ p i) ∂ν N ∂μ N) atTop
      (𝓝 (ENNReal.ofReal (∫ ω, momP e p (Y ω) ∂P))) ∧
    Tendsto (fun N ↦ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (∏ i,
        vecDot e (matVecMul (X N (u, ω) i).2 e) ^ q i) ∂ν N ∂μ N) atTop
      (𝓝 (ENNReal.ofReal (∫ ω, momQ e q (Y ω) ∂P))) := by
  refine ⟨tendsto_lintegral_of_poly μ ν P X Y hpoly (momP_nonneg e p) (continuous_momP e hp)
    (by obtain ⟨C, t, -, -, hb⟩ := momP_growth e hp; exact ⟨C, t, hb⟩), ?_⟩
  simpa only [momQ, ofReal_max_zero] using tendsto_lintegral_of_poly μ ν P X Y hpoly
    (momQ_nonneg e q) (continuous_momQ e hq) (by obtain ⟨C, t, -, -, hb⟩ := momQ_growth e hq; exact ⟨C, t, hb⟩)

end IntermittentField.Corollaries.Moments
