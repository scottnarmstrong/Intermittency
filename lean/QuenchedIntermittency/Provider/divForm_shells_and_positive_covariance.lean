module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.IsDivFormShell
public import QuenchedIntermittency.Frozen.Defs.integratedCovariance
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import QuenchedIntermittency.Ext.UpdB.ShellBounds.DivForm
import QuenchedIntermittency.Ext.UpdB.ShellLower.Main
import QuenchedIntermittency.Ext.UpdB.ShellTilt.DivForm

/-! Proof of `QuenchedIntermittency.divForm_shells_and_positive_covariance`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency.Provider

noncomputable section

/-- Theorem 3.23 (`01-statements.tex:418–425`).
(a) Every law with bounded divergence-form shells (any `M₁ > 0`) has an integrable covariance
(inner and outer integrals, vanishing for `|z| ≥ √d`) and `σ₀² = 0`; and Theorem 3.22(a) holds
with `M₁`, bounded divergence-form shells and `C(1+M₁)Λ√log(2+Λ)`.
(b) There is `C_reg ≥ 1`; for `σ_* > 0` there are `a₁ > 0`, `b₁, b₂, Λ_*` (depending on
`d, c*, σ_*`) with `g(Λ) = a₁Λ log(2+Λ) − b₁Λ − b₂ > C_regΛ` for `Λ ≥ Λ_*`, and for `κ`,
`Λ ≥ Λ_*` and `cap ≥ 1` a threshold `γ₀` with `Λγ₀^{−1/2} ≥ 2`, such that for `C_mol ∈ [0, cap]`,
`γ ≤ γ₀`, `p = Λγ^{−1/2}` and every law (bounded or not): the covariance certificates hold, and if
`σ₀² ≥ σ_*²`, the cell moments are integrable, `A^−(p) ≥ g(Λ)` at `ν = 0` and at the model's
viscosity for every `n` with `ϱ_{n+2} ≤ C_mol/h`; if `Λ = Λ_*`, `A^−(r) ≥ (r/p)g(Λ_*) > C_reg√γ r`
for every real `r ≥ p`, and almost surely `A^−(r) > C_reg√γ r ≥ Q^+(r;ξ)` for all `r ≥ p`, unit
`ξ`, `e′` (and all such `n` at positive viscosity). -/
theorem divForm_shells_and_positive_covariance (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    (∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
    ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar)
        (hRot : IsRotationInvariant M),
    ∀ M1 : ℝ, 0 < M1 → (∀ᵐ ω ∂M.P.toMeasure, IsDivFormShell (ω 0) M1) →
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      let C₀ : Vec d → ShellField d → ℝ := fun z j ↦
        Matrix.trace ((j.val.1 z).transpose * j.val.1 0)
      (∀ z, Integrable (C₀ z) ρ.toMeasure) ∧
      Integrable (fun z ↦ ∫ j, C₀ z j ∂ρ.toMeasure) volume ∧
      (∀ z : Vec d, Real.sqrt d ≤ Book.Ch02.vecNorm z →
        (∫ j, C₀ z j ∂ρ.toMeasure) = 0) ∧
      integratedCovariance ρ hρ = 0) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ M1 : ℝ, 0 < M1 → ∀ Λ : ℝ, 1 ≤ Λ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 2 ≤ Λ * γ₀ ^ (-(1 / 2 : ℝ)) ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsDivFormShell (ω 0) M1) →
      (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      (∀ (p : ℝ), 2 ≤ p → ∀ (m n : ℤ) (hmn : n + 2 ≤ m) (e' : Vec d),
        Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hmn (z := 0) (z' := y) (by simp) ω)) e') ^ p) M.P.toMeasure) ∧
      (∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ structureFn M e' p (n + 2 + k) n (by omega)) ≤
          ((C * (1 + M1) * Λ * Real.sqrt (Real.log (2 + Λ)) : ℝ) : EReal)) ∧
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega)) ≤
          ((C * (1 + M1) * Λ * Real.sqrt (Real.log (2 + Λ)) : ℝ) : EReal)) ∧
    (∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ σs : ℝ, 0 < σs →
    ∃ a₁ b₁ b₂ Λs : ℝ, 0 < a₁ ∧
      let g : ℝ → ℝ := fun Λ ↦ a₁ * Λ * Real.log (2 + Λ) - b₁ * Λ - b₂
      (∀ Λ : ℝ, Λs ≤ Λ → Creg * Λ < g Λ) ∧
    ∀ κ : ℝ, 2 / 3 < κ → κ < 1 → ∀ Λ : ℝ, Λs ≤ Λ → ∀ cap : ℝ, 1 ≤ cap →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 2 ≤ Λ * γ₀ ^ (-(1 / 2 : ℝ)) ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → Cmol ≤ cap → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      let h : ℝ := blockLength κ γ
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar)
        (hRot : IsRotationInvariant M),
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      let C₀ : Vec d → ShellField d → ℝ := fun z j ↦
        Matrix.trace ((j.val.1 z).transpose * j.val.1 0)
      (∀ z, Integrable (C₀ z) ρ.toMeasure) ∧
      Integrable (fun z ↦ ∫ j, C₀ z j ∂ρ.toMeasure) volume ∧
      (∀ z : Vec d, Real.sqrt d ≤ Book.Ch02.vecNorm z →
        (∫ j, C₀ z j ∂ρ.toMeasure) = 0) ∧
      (σs ^ 2 ≤ integratedCovariance ρ hρ →
      (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      (∀ (p : ℝ), 2 ≤ p → ∀ (m n : ℤ) (hmn : n + 2 ≤ m) (e' : Vec d),
        Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hmn (z := 0) (z' := y) (by simp) ω)) e') ^ p) M.P.toMeasure) ∧
      let A0m : ℝ → Vec d → EReal := fun r e' ↦
        lowerLogRate (fun k ↦ inviscidStructureFn M e' r ((k : ℤ) + 2) (by omega))
      let Anm : ℤ → ℝ → Vec d → EReal := fun n r e' ↦
        lowerLogRate (fun k ↦ structureFn M e' r (n + 2 + k) n (by omega))
      (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ((g Λ : ℝ) : EReal) ≤ A0m p e') ∧
      (∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ((g Λ : ℝ) : EReal) ≤ Anm n p e') ∧
      (Λ = Λs → ∀ r : ℝ, p ≤ r →
        Creg * Real.sqrt γ * r < r / p * g Λs ∧
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ((r / p * g Λs : ℝ) : EReal) ≤ A0m r e') ∧
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
          ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ((r / p * g Λs : ℝ) : EReal) ≤ Anm n r e') ∧
      (Λ = Λs → ∀ᵐ ω ∂M.P.toMeasure, ∀ r : ℝ, p ≤ r →
        ∀ ξ e' : Vec d, Book.Ch02.vecNorm ξ = 1 → Book.Ch02.vecNorm e' = 1 →
        ((Creg * Real.sqrt γ * r : ℝ) : EReal) < A0m r e' ∧
        upperLogRate (fun k ↦
            ENNReal.ofReal (inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ≤
          ((Creg * Real.sqrt γ * r : ℝ) : EReal)) ∧
      (Λ = Λs → ∀ᵐ ω ∂M.P.toMeasure, ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ r : ℝ, p ≤ r →
        ∀ ξ e' : Vec d, Book.Ch02.vecNorm ξ = 1 → Book.Ch02.vecNorm e' = 1 →
        ((Creg * Real.sqrt γ * r : ℝ) : EReal) < Anm n r e' ∧
        upperLogRate (fun k ↦ ENNReal.ofReal (spatialAvg M r (n + 2 + k) n (by omega) ξ ω)) ≤
          ((Creg * Real.sqrt γ * r : ℝ) : EReal)))) :=
  ⟨divForm_shells_covariance d hd cstar hcstar, divForm_shells_rate d hd cstar hcstar,
    positive_covariance_growth d hd cstar hcstar⟩

end

end QuenchedIntermittency.Provider
