module

import IntermittentField.Provider.markedMoment_witness
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Frozen.Defs.unitShell
public import IntermittentField.Frozen.Defs.compositionPotential

/-! # `markedMoment_witness`

Source: *The intermittent field*, `sections/01-statements.tex:441-446, sections/10-second.tex:92-140`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.15(c), (e.F.witness) (`01-statements.tex:441-446`, proof 10:92-140): for every law `μ₀` of `j_0` there
is `I₀₁ > 0` (depending on `μ₀`) such that for every `x_* ∈ A_*` and admissible `𝔥` there is `C` (depending also on
`d`, `𝔥`, `x_*`) with, for every `k₀ ≥ 0` (`r = 3^{−k₀}`, `k₁ = k₀ + 1`), every model with this law of `j_0` (any
`γ > 0`, `ν`) and every `m`:
`|𝔐(A₀₁) + d₀₁I₀₁rᵈ| ≤ C r^{d+1}` and `|𝔐(C₀₁)| + |𝔐(C₁₀)| ≤ C r^{d+2}`,
`d₀₁ = 2(d+1)(d+3)/(3ᵈ d(d+2)(d+4))`. `c* ∈ (0, 3/2]` is quantified after `I₀₁` and `C` (the source
lists their dependencies: the law; `d`, `𝔥`, `x_*`). -/
theorem markedMoment_witness (d : ℕ) (hd : 2 ≤ d) (μ₀ : Measure (ShellField d)) :
    haveI : NeZero d := ⟨by omega⟩
    let e₁ : Vec d := Pi.single ⟨0, by omega⟩ 1
    ∃ I₀₁ : ℝ, 0 < I₀₁ ∧
      ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
        HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
        (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
      ∃ C : ℝ, ∀ k₀ : ℕ, ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 → ∀ γ : ℝ, 0 < γ →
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
        let r : ℝ := ((3 : ℝ) ^ k₀)⁻¹
        let d₀₁ : ℝ := 2 * (d + 1) * (d + 3) / ((3 : ℝ) ^ d * d * (d + 2) * (d + 4))
        |𝔐A + d₀₁ * I₀₁ * r ^ d| ≤ C * r ^ (d + 1) ∧
          |𝔐C k₀ (k₀ + 1)| + |𝔐C (k₀ + 1) k₀| ≤ C * r ^ (d + 2) :=
  by exact IntermittentField.Provider.markedMoment_witness d hd μ₀

end

end IntermittentField
