module

import IntermittentField.Provider.tendsto_markedMoment_gradMatrix
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.secondVariation
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Frozen.Defs.unitShell
public import IntermittentField.Frozen.Defs.shellResponseC1

/-! # `tendsto_markedMoment_gradMatrix`

Source: *The intermittent field*, `sections/01-statements.tex:448-450, sections/10-second.tex:142`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.15(c), (e.F.marked) for the field `B` (`01-statements.tex:447-450`, proof 10:142): if the law of `j_0`
is fixed (`μ₀`) and `ϱ_m → ρ₀ ∈ [0, ∞)` as `γ → 0` (models `M N`, `γ_N → 0`; `ν`, `m` may vary), then for every `k₀`
(`k₁ = k₀ + 1`), `x_*`, `𝔥`: for every `N`, `⟨Be₁, φ⟩L₀L₁` and `⟨δBe₁, φ⟩L₀L₁` are integrable with equal expectations,
and `γ⁻¹E[⟨Be₁, φ⟩L₀L₁] − c₀²𝔐(A₀₁) → 0`, `c₀ = (c*(1+ρ₀))^{−1/2}` (`𝔐` computed on the same model; it depends only on
`μ₀`). -/
theorem tendsto_markedMoment_gradMatrix (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ : ℕ) (μ₀ : Measure (ShellField d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N))
    (hlaw : ∀ N, (M N).P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (ρ₀ : ℝ) (hρ₀ : 0 ≤ ρ₀)
    (hϱ : Tendsto (fun N ↦ molecularRatio (M N).nu (γ N) cstar (m N)) atTop (𝓝 ρ₀)) :
    haveI : NeZero d := ⟨by omega⟩
    let e₁ : Vec d := Pi.single ⟨0, by omega⟩ 1
    ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
      HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
      (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
    let J : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun N k ω x ↦
      unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
    let V : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N k ω ↦
      shellResponseGrad fun x ↦ J N k ω x *ᵥ e₁
    let L : ℕ → ℕ → (ℤ → ShellField d) → ℝ := fun N k ω ↦
      fderiv ℝ (shellResponseC1 fun x ↦ J N k ω x *ᵥ e₁) xstar (Pi.single ⟨1, by omega⟩ 1)
    let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
    let markB : ℕ → (ℤ → ShellField d) → ℝ := fun N ω ↦
      (∫ x in cube (0 : Vec d) 0, (gradMatrix (M N).nu_pos (m N) ω ((3 : ℝ) ^ (m N) • x) *ᵥ e₁) ⬝ᵥ
        φ x) * L N k₀ ω * L N (k₀ + 1) ω
    let markδB : ℕ → (ℤ → ShellField d) → ℝ := fun N ω ↦
      (∫ x in cube (0 : Vec d) 0, (secondVariation (M N).nu_pos (m N) k₀ (k₀ + 1) ω x *ᵥ e₁) ⬝ᵥ
        φ x) * L N k₀ ω * L N (k₀ + 1) ω
    let 𝔐A : ℕ → ℝ := fun N ↦ ∫ ω, (∫ x in cube (0 : Vec d) 0,
        shellResponseGrad (fun y ↦ J N k₀ ω y *ᵥ V N (k₀ + 1) ω y + J N (k₀ + 1) ω y *ᵥ V N k₀ ω y) x ⬝ᵥ
          φ x) * L N k₀ ω * L N (k₀ + 1) ω ∂(M N).P.toMeasure
    let c₀ : ℝ := (cstar * (1 + ρ₀)) ^ (-(1 / 2 : ℝ))
    (∀ N, Integrable (markB N) (M N).P.toMeasure ∧ Integrable (markδB N) (M N).P.toMeasure ∧
      ∫ ω, markB N ω ∂(M N).P.toMeasure = ∫ ω, markδB N ω ∂(M N).P.toMeasure) ∧
    Tendsto (fun N ↦ (γ N)⁻¹ * ∫ ω, markB N ω ∂(M N).P.toMeasure - c₀ ^ 2 * 𝔐A N)
      atTop (𝓝 0) :=
  by exact IntermittentField.Provider.tendsto_markedMoment_gradMatrix d hd cstar hcstar k₀ μ₀ γ hγ hγ0 M hM hRot hlaw m ρ₀ hρ₀ hϱ

end

end IntermittentField
