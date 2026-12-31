module

import MatrixChaos.Provider.tendsto_integral_sepChaos_tree
public import MatrixChaos.Frozen.Defs.DoubleLimitHyp
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.sepChaos
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `tendsto_integral_sepChaos_tree`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:431-434`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

/-- Theorem 4.7: let `𝖢 = Ĉ`, `k₀` satisfy (K1) with `κ₀ = 1`, and, for `γ > 0`, `E^γ` be the
separable ordered chaos with a coupling `β(γ)`, `β(γ)² = γ`. Let `x_i`, `u_i ≥ 0`, depending on
`γ`, satisfy (e.double.hyp), and `𝒯` be a tree whose marked vertices have the heights `λ_i` and
branch heights `λ_ij`. Then `(E^γ_{u_i}(x_i))_i → (𝐅^𝒯(v_i))_i` in law as `γ → 0`, and
`E[f(E^γ_{u_1}(x_1), …)] → E[f(𝐅^𝒯(v_1), …)]` for every continuous `f` of polynomial growth. -/
theorem tendsto_integral_sepChaos_tree (hd : 2 ≤ d) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀) (β : ℝ → ℝ) (hβ : ∀ γ, 0 < γ → β γ ^ 2 = γ)
    {m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)} {u : ℝ → Fin m → ℝ}
    (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i) {lam : Fin m → ℝ}
    {lam₂ : Fin m → Fin m → ℝ} (h : DoubleLimitHyp x u lam lam₂) (T : RootedMetricTree m)
    (hTh : T.height = lam) (hTb : T.branchHeight = lam₂)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ} (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ξ : Sym2 T.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀)) :
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun γ => ∫ ω, f (fun i => sepChaos hX (β γ) (u γ i).toNNReal (x γ i) ω) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    ∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      (∀ γ, 0 < γ →
        Integrable (fun ω => f (fun i => sepChaos hX (β γ) (u γ i).toNNReal (x γ i) ω)) P) ∧
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
      Tendsto (fun γ => ∫ ω, f (fun i => sepChaos hX (β γ) (u γ i).toNNReal (x γ i) ω) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁)) :=
  by exact MatrixChaos.Provider.tendsto_integral_sepChaos_tree hd hk₀ hk₀1 hX β hβ hu h T hTh hTb hG₀ hΞ

end MatrixChaos
