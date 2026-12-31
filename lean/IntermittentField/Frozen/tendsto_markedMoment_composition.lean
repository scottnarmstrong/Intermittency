module

import IntermittentField.Provider.tendsto_markedMoment_composition
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsSingleShellMap
public import IntermittentField.Frozen.Defs.compositionPotential

/-! # `tendsto_markedMoment_composition`

Source: *The intermittent field*, `sections/01-statements.tex:451, sections/10-second.tex:144-150`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.15(c), (e.F.marked) for compositions, and the inner map (`01-statements.tex:451`, proof 10:144-150):
fix `μ₀` (models `M N`, `γ_N → 0`; `ν`, `m` may vary), `k₀` (`k₁ = k₀ + 1`), `x_*`, `𝔥`. Let `U` be a
composition of `n` independent single-shell maps of distinct indices `ι j` (injective) and amplitude
`c₀`, applied in the order `j = 0, …, n−1`, among them the maps `j₀`, `j₁` of indices `k₀`, `k₁`
(product space `ℙ_N ⊗ ⊗_j Q_j`; `U_{s₀s₁}` uses `Φ^{s₀}` at `j₀`, `Φ^{s₁}` at `j₁` and `Φ^+` elsewhere).
Then `γ⁻¹E[⟨(D δU)ᵗe₁, φ⟩L₀L₁] − c₀²𝔐(C₀₁) → 0` (distributional derivative,
`⟨(D δU)ᵗe₁, φ⟩ = −∫_D (e₁ · δU) Δ𝔥` as in 10:148; `Ψ` need not be differentiable) if the map of index `k₁` is applied before that of
index `k₀` (`j₁ < j₀`), and `− c₀²𝔐(C₁₀) → 0` otherwise; the same holds for `U ∘ Ψ` for every random
map `Ψ` of `D` into itself on a further independent factor `(Ω'', R)` with, for some `p > 2` and every
compact `K' ⊆ D`, `∫_{K'} E|Ψ_N(x) − x|^p dx ≤ C_{K'} γ_N^{p/2}`. -/
theorem tendsto_markedMoment_composition (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ : ℕ) (μ₀ : Measure (ShellField d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hlaw : ∀ N, (M N).P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (c₀ : ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    let e₁ : Vec d := Pi.single ⟨0, by omega⟩ 1
    ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
      HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
      (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
    ∀ (n : ℕ) (ι : Fin n → ℕ), Function.Injective ι → ∀ j₀ j₁ : Fin n, ι j₀ = k₀ → ι j₁ = k₀ + 1 →
    ∀ {Ω' : Fin n → Type} [∀ j, MeasurableSpace (Ω' j)] (Q : ∀ j, Measure (Ω' j))
      [∀ j, IsProbabilityMeasure (Q j)]
      (Φ : ∀ j, ℕ → Bool → (ℤ → ShellField d) → Ω' j → Vec d → Vec d),
      (∀ j, IsSingleShellMap M γ m (ι j) c₀ (Q j) (Φ j)) →
    let J : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun N k ω x ↦
      unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
    let L : ℕ → ℕ → (ℤ → ShellField d) → ℝ := fun N k ω ↦
      fderiv ℝ (shellResponseC1 fun x ↦ J N k ω x *ᵥ e₁) xstar (Pi.single ⟨1, by omega⟩ 1)
    let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
    let lap𝔥 : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ φ y l) x (Pi.single l 1)
    let 𝔐C : ℕ → ℕ → ℕ → ℝ := fun N i j ↦ ∫ ω, (-∫ x in cube (0 : Vec d) 0,
        compositionPotential (J N i ω) (J N j ω) e₁ x * lap𝔥 x) * L N k₀ ω * L N (k₀ + 1) ω
          ∂(M N).P.toMeasure
    let U : ℕ → Bool → Bool → (ℤ → ShellField d) → (∀ j, Ω' j) → Vec d → Vec d :=
      fun N s₀ s₁ ω ω' ↦ (List.ofFn fun j : Fin n ↦
        Φ j N (if j = j₀ then s₀ else if j = j₁ then s₁ else true) ω (ω' j)).foldl
          (fun F g ↦ g ∘ F) id
    let δ : (Bool → Bool → Vec d → Vec d) → Vec d → Vec d := fun F x ↦
      (1 / 4 : ℝ) • (F true true x - F true false x - F false true x + F false false x)
    let pairD : (Vec d → Vec d) → ℝ := fun F ↦ -∫ x in cube (0 : Vec d) 0, e₁ ⬝ᵥ F x * lap𝔥 x
    (j₁ < j₀ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2) *
        L N k₀ q.1 * L N (k₀ + 1) q.1 ∂((M N).P.toMeasure.prod (Measure.pi Q)) -
        c₀ ^ 2 * 𝔐C N k₀ (k₀ + 1)) atTop (𝓝 0)) ∧
    (j₀ < j₁ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2) *
        L N k₀ q.1 * L N (k₀ + 1) q.1 ∂((M N).P.toMeasure.prod (Measure.pi Q)) -
        c₀ ^ 2 * 𝔐C N (k₀ + 1) k₀) atTop (𝓝 0)) ∧
    ∀ {Ω'' : Type} [MeasurableSpace Ω''] (R : Measure Ω'') [IsProbabilityMeasure R]
      (Ψ : ℕ → Ω'' → Vec d → Vec d),
      (∀ N, Measurable fun q : Ω'' × Vec d ↦ Ψ N q.1 q.2) →
      (∀ N ω'', MapsTo (Ψ N ω'') (cube (0 : Vec d) 0) (cube (0 : Vec d) 0)) →
      (∃ p : ℝ, 2 < p ∧ ∀ K' : Set (Vec d), IsCompact K' → K' ⊆ cube (0 : Vec d) 0 →
        ∃ C : ℝ, ∀ N, ∫⁻ x in K', ∫⁻ ω'', ‖Ψ N ω'' x - x‖ₑ ^ p ∂R ≤
          ENNReal.ofReal (C * γ N ^ (p / 2))) →
      (j₁ < j₀ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦
          U N s₀ s₁ q.1 q.2.1 ∘ Ψ N q.2.2) * L N k₀ q.1 * L N (k₀ + 1) q.1
          ∂((M N).P.toMeasure.prod ((Measure.pi Q).prod R)) -
          c₀ ^ 2 * 𝔐C N k₀ (k₀ + 1)) atTop (𝓝 0)) ∧
      (j₀ < j₁ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦
          U N s₀ s₁ q.1 q.2.1 ∘ Ψ N q.2.2) * L N k₀ q.1 * L N (k₀ + 1) q.1
          ∂((M N).P.toMeasure.prod ((Measure.pi Q).prod R)) -
          c₀ ^ 2 * 𝔐C N (k₀ + 1) k₀) atTop (𝓝 0)) :=
  by exact IntermittentField.Provider.tendsto_markedMoment_composition d hd cstar hcstar k₀ μ₀ γ hγ hγ0 M hM hlaw m c₀

end

end IntermittentField
