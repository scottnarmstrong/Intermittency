module

import LagrangianIntermittency.Provider.affine_approximation_cell
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # `affine_approximation_cell`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:566-575`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

/-- Proposition 4.7 (`01-statements.tex:566–575`), affine approximation around a cell, `e.affine`. For
`q ≥ 1`: `γ₃ > 0` depends only on the data, `R` and `q` (a function `γ₃ R`), `C` only on the data, `q` and `Λ`
(a function `C Λ`). For a law with `γ ≤ γ₃(R)`, every `ν`, unit `ξ`, `m ≥ n + 32` with `ϱ_{n+2} ≤ R` and
`H_m(n) ≤ Λ`, `u = u_m[ξ]` (the continuous representative) and `K' = min{⌊|log₃γ|/(16(d+1))⌋, ⌊(m−n)/4⌋ − 4}`:
`𝔼[⨍_{Q = y+□_n ∈ 𝒞_n(□_{m−2})} (3^{−n} sup_{x,x' ∈ y+□_{n+K'}} |u(x) − u(x') − 𝔹_Qξ·(x−x')|)^q]^{1/q}
≤ C (γ^{1/(4(d+1))} + 3^{−K'})`. The supremum is taken in `ℝ≥0∞` and asserted finite (it is: `u` is
continuous); the measurability clause is stated for each cell. -/
theorem affine_approximation_cell (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (q : ℝ) (hq : 1 ≤ q) :
    ∃ γ₃ C : ℝ → ℝ, (∀ R, 0 < γ₃ R) ∧
    ∀ R Λ γ : ℝ, 0 < γ → γ ≤ γ₃ R →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ n m : ℤ, n + 32 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      height M.nu γ cstar m n ≤ Λ →
      haveI : NeZero d := ⟨by omega⟩
      let K' : ℤ := min ⌊|Real.logb 3 γ| / (16 * (d + 1))⌋ (⌊((m - n : ℤ) : ℝ) / 4⌋ - 4)
      let S : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞ := fun y ω ↦
        ⨆ x ∈ cube (latticePt n y) (n + K'), ⨆ x' ∈ cube (latticePt n y) (n + K'),
          ENNReal.ofReal |continuousSolution M m ξ ω x - continuousSolution M m ξ ω x' -
            vecDot (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) (x - x')|
      let X : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun y ω ↦ (3 : ℝ) ^ (-n) * (S y ω).toReal
      (∀ y ∈ cellIndex d n (m - 2), ∀ ω, S y ω < ⊤) ∧
      (∀ y ∈ cellIndex d n (m - 2), AEMeasurable (X y) M.P.toMeasure) ∧
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ X y ω ^ q)
          ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C Λ * (γ ^ (1 / (4 * ((d : ℝ) + 1))) + (3 : ℝ) ^ (-K'))) :=
  by exact LagrangianIntermittency.Provider.affine_approximation_cell d hd cstar hcstar q hq

end

end LagrangianIntermittency
