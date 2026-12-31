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
public import QuenchedIntermittency.Frozen.Defs.IsLaplacianShell
public import QuenchedIntermittency.Frozen.Defs.IsShellLaw
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import QuenchedIntermittency.Ext.UpdB.ShellBounds.Laplacian
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.ExampleGrowth

/-! Proof of `QuenchedIntermittency.laplacian_shells`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency.Provider

noncomputable section

/-- Theorem 3.22 (`01-statements.tex:408–414`). There is `c_max ∈ (0, 3/2]` (depending only on `d`);
for every `c* ∈ (0, 3/2]`:
(a) there is `C` (depending only on `d, c*`) such that for `M₂ > 0` and `Λ ≥ 1` there is `γ₀ > 0`
with `Λγ₀^{−1/2} ≥ 2` such that for `γ ≤ γ₀`, `p = Λγ^{−1/2}` and every law with bounded Laplacian
shells with constant `M₂`: the cell moments are integrable, `A^+(p) ≤ C(1+M₂)Λ` at the model's
viscosity for every `n` (no molecular condition) and at `ν = 0`;
(b) if `c* ≤ c_max`, there are `C_reg ≥ 1`, a law of the shell `ρ` with bounded Laplacian shells
with constant `M₂` and numbers `b`, `a > C_reg`, `Λ_* ≥ 2` with `(a − C_reg)Λ_* > b`, all chosen
before `κ` and the molecular cap, such that for each `κ` and `cap ≥ 1` there is `γ₀ > 0` with: for
every `C_mol ∈ [0, cap]`, `γ ≤ γ₀` and every law at `γ` with shell-zero law `ρ`, the cell moments
are integrable, `A^−(r) ≥ a√γ r − b` for real `r ≥ 2` at `ν = 0` and at the model's viscosity for
every `n` with `ϱ_{n+2} ≤ C_mol/h`, and almost surely `A^−(r) > Q^+(r;ξ)` for all
`r ≥ Λ_*γ^{−1/2}`, all unit `ξ`, `e′` (and all such `n` at positive viscosity). -/
theorem laplacian_shells (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ cmax : ℝ, 0 < cmax ∧ cmax ≤ 3 / 2 ∧
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    (∃ C : ℝ, 0 < C ∧ ∀ M2 : ℝ, 0 < M2 → ∀ Λ : ℝ, 1 ≤ Λ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 2 ≤ Λ * γ₀ ^ (-(1 / 2 : ℝ)) ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsLaplacianShell (ω 0) M2) →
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
          ((C * (1 + M2) * Λ : ℝ) : EReal)) ∧
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega)) ≤
          ((C * (1 + M2) * Λ : ℝ) : EReal)) ∧
      (cstar ≤ cmax → ∃ Creg : ℝ, 1 ≤ Creg ∧
    ∃ (ρ : ProbabilityMeasure (ShellField d)) (M2 b a Λs : ℝ), 0 < M2 ∧ Creg < a ∧ 2 ≤ Λs ∧
      b < (a - Creg) * Λs ∧ IsShellLaw cstar ρ ∧ (∀ᵐ j ∂ρ.toMeasure, IsLaplacianShell j M2) ∧
    ∀ κ : ℝ, 2 / 3 < κ → κ < 1 → ∀ cap : ℝ, 1 ≤ cap →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ Cmol : ℝ, 0 ≤ Cmol → Cmol ≤ cap → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ →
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
      (∀ r : ℝ, 2 ≤ r → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ((a * Real.sqrt γ * r - b : ℝ) : EReal) ≤
          lowerLogRate (fun k ↦ inviscidStructureFn M e' r ((k : ℤ) + 2) (by omega))) ∧
      (∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
        ∀ r : ℝ, 2 ≤ r → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ((a * Real.sqrt γ * r - b : ℝ) : EReal) ≤
          lowerLogRate (fun k ↦ structureFn M e' r (n + 2 + k) n (by omega))) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ r : ℝ, Λs * γ ^ (-(1 / 2 : ℝ)) ≤ r →
        ∀ ξ e' : Vec d, Book.Ch02.vecNorm ξ = 1 → Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦
            ENNReal.ofReal (inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) <
          lowerLogRate (fun k ↦ inviscidStructureFn M e' r ((k : ℤ) + 2) (by omega))) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ n : ℤ,
        molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
        ∀ r : ℝ, Λs * γ ^ (-(1 / 2 : ℝ)) ≤ r →
        ∀ ξ e' : Vec d, Book.Ch02.vecNorm ξ = 1 → Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ ENNReal.ofReal (spatialAvg M r (n + 2 + k) n (by omega) ξ ω)) <
          lowerLogRate (fun k ↦ structureFn M e' r (n + 2 + k) n (by omega))) :=
  by
    obtain ⟨cmax, hcmax, hcmax', hgrowth⟩ := laplacian_shells_growth d hd
    exact ⟨cmax, hcmax, hcmax', fun cstar hc hc' ↦
      ⟨laplacian_shells_rate d hd cstar ⟨hc, hc'⟩, hgrowth cstar hc⟩⟩

end

end QuenchedIntermittency.Provider
