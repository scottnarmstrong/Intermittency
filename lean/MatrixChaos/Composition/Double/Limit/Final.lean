module

public import MatrixChaos.Composition.Double.Limit.Cascade
public import MatrixChaos.Composition.Double.Limit.Moment
public import MatrixChaos.Composition.Double.Limit.Transfer
import MatrixChaos.Frozen.identDistrib_edgeProduct_brownianSL
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Transfer of the three conclusions of Theorem 3.6(ii)

If `E ∑ᵢ |A^γ_i - B^γ_i|_F² → 0`, `(B^γ)` converges in law to the tuple of tree products
`(𝐅^𝒯(v_i))_i` with `Z` having moments of all orders, and `(A^γ)` has moments of all orders,
bounded uniformly in `γ`, then `(A^γ)` satisfies the three conclusions of Theorem 3.6(ii): convergence
in law, convergence of `E f` for `f` continuous of polynomial growth, and convergence of the
moments of the lognormal cascade (`sections/07-pf-composition.tex:71`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d m : ℕ}

open Classical in
theorem tendsto_integral_tree_of_sq_close (hd : 2 ≤ d) {lam : Fin m → ℝ} (T : RootedMetricTree m)
    (hTh : T.height = lam) {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {Ω₁ : Type*} [MeasurableSpace Ω₁]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {Ξ : Sym2 T.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀)) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : ℝ → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hAm : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, AEMeasurable (A γ) P)
    (hBm : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, AEMeasurable (B γ) P)
    (hB1 : ∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun γ => ∫ ω, f (B γ ω) ∂P) (𝓝[>] 0)
        (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁)))
    (hZint : ∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁)
    (hAint : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ k : ℕ,
      Integrable (fun ω => (1 + ∑ i, frobNorm (A γ ω i)) ^ k) P)
    (hAmom : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∫ ω, (1 + ∑ i, frobNorm (A γ ω i)) ^ k ∂P ≤ M)
    (hABint : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      Integrable (fun ω => ∑ i, frobNorm (A γ ω i - B γ ω i) ^ 2) P)
    (hAB : Tendsto (fun γ => ∫ ω, ∑ i, frobNorm (A γ ω i - B γ ω i) ^ 2 ∂P) (𝓝[>] 0) (𝓝 0)) :
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun γ => ∫ ω, f (A γ ω) ∂P) (𝓝[>] 0)
        (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω => f (A γ ω)) P) ∧
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
      Tendsto (fun γ => ∫ ω, f (A γ ω) ∂P) (𝓝[>] 0)
        (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
    ∀ {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
      (N : Sym2 T.V → Ω₂ → ℝ), iIndepFun (fun E : T.G.edgeSet => N E) P₂ →
      (∀ E ∈ T.G.edgeSet, HasLaw (N E) (gaussianReal 0 (T.len E).toNNReal) P₂) →
      (∀ f : (Fin m → ℝ) →ᵇ ℝ,
        Tendsto (fun γ => ∫ ω, f (cascadeMap lam e (A γ ω)) ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => ∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ∂P₂))) ∧
      ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) →
        (∀ γ ∈ Set.Ioc (0 : ℝ) 1,
          Integrable (fun ω => ∏ i, cascadeMap lam e (A γ ω) i ^ q i) P) ∧
        Integrable (fun ω => ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i) P₂ ∧
        Tendsto (fun γ => ∫ ω, ∏ i, cascadeMap lam e (A γ ω) i ^ q i ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i ∂P₂)) := by
  have hJ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Set.Ioc (0 : ℝ) 1 :=
    (nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem zero_lt_one
  have hZm : AEMeasurable (fun ω i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) P₁ :=
    (identDistrib_edgeProduct_brownianSL hd hG₀ (T := T) (T' := T) rfl rfl hΞ hΞ).aemeasurable_fst
  have hbcf := tendsto_integral_bcf_of_sq_close hAm hBm hZm hB1 hABint hAB
  have hpoly (k : ℕ) : Continuous (fun M : Fin m → Matrix (Fin d) (Fin d) ℝ =>
      (1 + ∑ i, frobNorm (M i)) ^ k) ∧
      ∃ (C : ℝ) (j : ℕ), ∀ M : Fin m → Matrix (Fin d) (Fin d) ℝ,
        |(1 + ∑ i, frobNorm (M i)) ^ k| ≤ C * (1 + ∑ i, frobNorm (M i)) ^ j := by
    refine ⟨?_, 1, k, fun M => ?_⟩
    · refine (continuous_const.add (continuous_finsetSum _ fun i _ => ?_)).pow k
      simpa [Function.comp_def] using
        (continuous_frobNorm_rpow (d := d) zero_le_one).comp (continuous_apply i)
    · rw [one_mul, abs_of_nonneg (pow_nonneg (add_nonneg zero_le_one
        (Finset.sum_nonneg fun _ _ => frobNorm_nonneg _)) _)]
  have hZmom (k : ℕ) : Integrable (fun ω => (1 + ∑ i, frobNorm
      (T.edgeProduct (fun E => Ξ E ω) (T.mark i))) ^ k) P₁ :=
    hZint _ (hpoly k).1 (hpoly k).2
  have hc2 : ∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω => f (A γ ω)) P) ∧
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
      Tendsto (fun γ => ∫ ω, f (A γ ω) ∂P) (𝓝[>] 0)
        (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁)) := by
    intro f hf ⟨C, k, hk⟩
    obtain ⟨hZi, hlim⟩ := tendsto_integral_poly_of_bcf hAm hZm hbcf
      (fun k => (hAmom k).imp fun M hM => (hJ.and hM).mono fun γ ⟨hγ, h⟩ => ⟨hAint γ hγ k, h⟩)
      hZmom hf hk
    exact ⟨fun γ hγ => (integrable_poly_of_moments (hAm γ hγ) hf hk (hAint γ hγ k)
      (hAint γ hγ (2 * k))).1, hZi, hlim⟩
  refine ⟨hbcf, hc2, fun e he Ω₂ _ P₂ _ N hind hlaw => ?_⟩
  have hid := identDistrib_cascade hd hG₀ T hTh hΞ he P₂ N hind hlaw
  refine ⟨fun f => ?_, fun q hq => ?_⟩
  · have h1 := hbcf (f.compContinuous ⟨cascadeMap lam e, continuous_cascadeMap lam e⟩)
    have h2 := (hid.comp f.continuous.measurable).integral_eq
    simp only [Function.comp_def] at h2
    rw [← h2]
    exact h1
  · obtain ⟨hcont, hgrow⟩ := cascadeMap_prod_rpow_bound (lam := lam) he hq
    obtain ⟨h1, h2, h3⟩ := hc2 _ hcont hgrow
    have hmeas : Measurable fun v : Fin m → ℝ => ∏ i, v i ^ q i :=
      Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const (q i)
    have hid' := hid.comp hmeas
    refine ⟨h1, hid'.integrable_iff.1 h2, ?_⟩
    have := hid'.integral_eq
    simp only [Function.comp_def] at this
    rw [← this]
    exact h3

end MatrixChaos
