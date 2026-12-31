module

import MatrixChaos.Provider.tendsto_integral_eulerLimit_tree
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.chat
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `tendsto_integral_eulerLimit_tree`

Source: *Matrix multiplicative chaos*, `sections/06-pf-brownian.tex:59-64`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

/-- Lemma 6.1(ii): let `λ_i ∈ [0, Λ]`, `λ_ij` satisfy (e.tree.data), and `𝒯` be a tree with
these heights and branch heights. For `γ ∈ (0, 1]` let `(B^γ_1, …, B^γ_m)` be a continuous
centred Gaussian process on `[0, Λ]` with independent increments, `B^γ_i(0) = 0`, and
(e.tree.limit.cov) with measurable `Σ^γ_ij` bounded by `C₀` and
`Σ^γ_ij(τ) → 1{τ < λ_ij} Ĉ` for almost every `τ`. Let `H^γ_i(Λ)` be the solution of
`dH = dB^γ_i H` at `Λ` (the `L²(P)` limit of the dyadic Euler products). Then
`(H^γ_i(Λ))_i → (𝐅^𝒯(v_i))_i` in law, and `E[f((H^γ_i(Λ))_i)] → E[f((𝐅^𝒯(v_i))_i)]` for every
continuous `f` of polynomial growth, as `γ → 0`. -/
theorem tendsto_integral_eulerLimit_tree (hd : 2 ≤ d) {m : ℕ} (Λ : ℝ≥0) (C₀ : ℝ)
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) Λ)
    (htd : IsTreeData lam lam₂) (T : RootedMetricTree m) (hTh : T.height = lam)
    (hTb : T.branchHeight = lam₂)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ℝ → ℝ≥0 → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ)
    (Sig : ℝ → Fin m → Fin m → ℝ → Fin d → Fin d → Fin d → Fin d → ℝ)
    (hBm : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ τ, Measurable (B γ τ))
    (hBc : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ ω, ContinuousOn (fun τ => B γ τ ω) (Set.Iic Λ))
    (hB0 : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ᵐ ω ∂P, B γ 0 ω = 0)
    (hBg : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, IsGaussianProcess (fun τ : Set.Iic Λ => B γ τ) P)
    (hBi : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, HasIndepIncrements (fun τ : Set.Iic Λ => B γ τ) P)
    (hBe : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ τ ≤ Λ, ∀ i k l, ∫ ω, B γ τ ω i k l ∂P = 0)
    (hSigm : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j k l k' l', Measurable fun ρ => Sig γ i j ρ k l k' l')
    (hSigb : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, ∀ ρ ∈ Set.Icc (0 : ℝ) Λ, ∀ k l k' l',
      |Sig γ i j ρ k l k' l'| ≤ C₀)
    (hBcov : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ τ ≤ Λ, ∀ i j k l k' l',
      ∫ ω, B γ τ ω i k l * B γ τ ω j k' l' ∂P = ∫ ρ in (0 : ℝ)..τ, Sig γ i j ρ k l k' l')
    (hSiglim : ∀ i j, ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) Λ →
      Tendsto (fun γ => Sig γ i j τ) (𝓝[>] 0) (𝓝 (if τ < lam₂ i j then chat d else 0)))
    (H : ℝ → Fin m → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i,
      TendstoInL2 P (fun n : ℕ => eulerProduct (fun τ ω => B γ τ ω i) 1 Λ (2 ^ n)) atTop (H γ i))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ} (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ξ : Sym2 T.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀)) :
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun γ => ∫ ω, f (fun i => H γ i ω) ∂P) (𝓝[>] 0)
        (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    ∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω => f (fun i => H γ i ω)) P) ∧
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
      Tendsto (fun γ => ∫ ω, f (fun i => H γ i ω) ∂P) (𝓝[>] 0)
        (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁)) :=
  by exact MatrixChaos.Provider.tendsto_integral_eulerLimit_tree hd Λ C₀ hlam htd T hTh hTb B Sig hBm hBc hB0 hBg hBi hBe hSigm hSigb hBcov hSiglim H hH hG₀ hΞ

end MatrixChaos
