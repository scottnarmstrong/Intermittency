module

import IntermittentField.Provider.tendsto_composition_signedDerivative
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsSingleShellMap
public import IntermittentField.Frozen.Defs.compositionPotential

/-! # `tendsto_composition_signedDerivative`

Source: *The intermittent field*, `sections/01-statements.tex:436, sections/10-second.tex:74-87`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix DivergenceFormProcess.Form
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.15(b), first sentence (`01-statements.tex:436`, proof 10:74-87): fix the law `μ₀` of `j_0`; for
independent single-shell maps `Φ_{k₀}`, `Φ_{k₁}` of amplitude `c₀` (own random elements, laws `Q₀`,
`Q₁`, product space `ℙ_N ⊗ Q₀ ⊗ Q₁`) and `U = Φ_{k₀} ∘ Φ_{k₁}`, `γ⁻¹(D δU)ᵗ e → c₀² C₀₁ e` in
distributions on `D`, and for `U = Φ_{k₁} ∘ Φ_{k₀}`, `γ⁻¹(D δU)ᵗ e → c₀² C₁₀ e`; the limit is that of
10:56 ("the two fields are functions of the same shells, and their difference tends to zero"): for
every `w ∈ C_c^∞(D; ℝ^d)` and `p ∈ [1, ∞)`, `E|⟨γ⁻¹(D δU)ᵗe − c₀²C₀₁e, w⟩|^p → 0`, where
`⟨(D δU)ᵗe, w⟩ = ⟨∇(e · δU), w⟩ = −∫ (e · δU) ∇·w` (distributional derivative) and `⟨C₀₁e, w⟩ = ⟨∇z_c, w⟩ = −∫ z_c ∇·w`. `δU = ¼∑ s₀s₁U_{s₀s₁}`,
`U_{s₀s₁}` built with `Φ_{k₀}^{s₀}`, `Φ_{k₁}^{s₁}`. `ν` and `m` may vary with `N`; `e ∈ ℝ^d` is any
vector. -/
theorem tendsto_composition_signedDerivative (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ k₁ : ℕ) (hk : k₀ < k₁) (μ₀ : Measure (ShellField d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hlaw : ∀ N, (M N).P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (c₀ : ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ {Ω₀ Ω₁ : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] (Q₀ : Measure Ω₀) (Q₁ : Measure Ω₁)
      [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
      (Φ₀ : ℕ → Bool → (ℤ → ShellField d) → Ω₀ → Vec d → Vec d)
      (Φ₁ : ℕ → Bool → (ℤ → ShellField d) → Ω₁ → Vec d → Vec d),
      IsSingleShellMap M γ m k₀ c₀ Q₀ Φ₀ → IsSingleShellMap M γ m k₁ c₀ Q₁ Φ₁ →
    ∀ (e : Vec d) (p : ℝ), 1 ≤ p →
    ∀ w : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w →
      tsupport w ⊆ cube (0 : Vec d) 0 →
      let J : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun N k ω x ↦
        unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
      let divw : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ w y l) x (Pi.single l 1)
      let pairD : (Vec d → Vec d) → ℝ := fun F ↦ -∫ x, e ⬝ᵥ F x * divw x
      let δ : ((Bool → Bool → Vec d → Vec d)) → Vec d → Vec d := fun U x ↦
        (1 / 4 : ℝ) • (U true true x - U true false x - U false true x + U false false x)
      Tendsto (fun N ↦ ∫⁻ q, ‖(γ N)⁻¹ * pairD (δ fun s₀ s₁ ↦
            Φ₀ N s₀ q.1 q.2.1 ∘ Φ₁ N s₁ q.1 q.2.2) +
          c₀ ^ 2 * ∫ x, compositionPotential (J N k₀ q.1) (J N k₁ q.1) e x * divw x‖ₑ ^ p
          ∂((M N).P.toMeasure.prod (Q₀.prod Q₁))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ∫⁻ q, ‖(γ N)⁻¹ * pairD (δ fun s₀ s₁ ↦
            Φ₁ N s₁ q.1 q.2.2 ∘ Φ₀ N s₀ q.1 q.2.1) +
          c₀ ^ 2 * ∫ x, compositionPotential (J N k₁ q.1) (J N k₀ q.1) e x * divw x‖ₑ ^ p
          ∂((M N).P.toMeasure.prod (Q₀.prod Q₁))) atTop (𝓝 0) :=
  by exact IntermittentField.Provider.tendsto_composition_signedDerivative d hd cstar hcstar k₀ k₁ hk μ₀ γ hγ hγ0 M hM hlaw m c₀

end

end IntermittentField
