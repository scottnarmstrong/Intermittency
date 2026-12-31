module

import IntermittentField.Provider.exists_markedMoment_ne
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Frozen.Defs.unitShell
public import IntermittentField.Frozen.Defs.compositionPotential

/-! # `exists_markedMoment_ne`

Source: *The intermittent field*, `sections/01-statements.tex:447, sections/10-second.tex:142`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.15(c), "Consequently" (`01-statements.tex:447`, proof 10:142): for the law `μ₀`, `x_*` and `𝔥` there is
`k_*` such that for every `k₀ ≥ k_*` (so for some `k₀ ≤ K − 2` once `K ≥ k_* + 2`), every model with this law (every
`c*`, `γ`) and every `m`, `𝔐(A₀₁) ≠ 𝔐(C₀₁)` and `𝔐(A₀₁) ≠ 𝔐(C₁₀)` (`k_*` depends on `d`, the law, `x_*`, `𝔥`: 10:142). -/
theorem exists_markedMoment_ne (d : ℕ) (hd : 2 ≤ d) (μ₀ : Measure (ShellField d)) :
    haveI : NeZero d := ⟨by omega⟩
    let e₁ : Vec d := Pi.single ⟨0, by omega⟩ 1
    ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
      HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
      (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
    ∃ kstar : ℕ, ∀ k₀ : ℕ, kstar ≤ k₀ → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 → ∀ γ : ℝ, 0 < γ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀ → ∀ m : ℤ,
        let J : ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun k ω x ↦
          unitShell γ m k ω ((3 : ℝ) ^ k • x)
        let V : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun k ω ↦
          shellResponseGrad fun x ↦ J k ω x *ᵥ e₁
        let L : ℕ → (ℤ → ShellField d) → ℝ := fun k ω ↦
          fderiv ℝ (shellResponseC1 fun x ↦ J k ω x *ᵥ e₁) xstar (Pi.single ⟨1, by omega⟩ 1)
        let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
        let lap𝔥 : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ φ y l) x (Pi.single l 1)
        let 𝔐A : ℝ := ∫ ω, (∫ x in cube (0 : Vec d) 0,
            shellResponseGrad (fun y ↦ J k₀ ω y *ᵥ V (k₀ + 1) ω y + J (k₀ + 1) ω y *ᵥ V k₀ ω y) x ⬝ᵥ
              φ x) * L k₀ ω * L (k₀ + 1) ω ∂M.P.toMeasure
        let 𝔐C : ℕ → ℕ → ℝ := fun i j ↦ ∫ ω, (-∫ x in cube (0 : Vec d) 0,
            compositionPotential (J i ω) (J j ω) e₁ x * lap𝔥 x) * L k₀ ω * L (k₀ + 1) ω
              ∂M.P.toMeasure
        𝔐A ≠ 𝔐C k₀ (k₀ + 1) ∧ 𝔐A ≠ 𝔐C (k₀ + 1) k₀ :=
  by exact IntermittentField.Provider.exists_markedMoment_ne d hd μ₀

end

end IntermittentField
