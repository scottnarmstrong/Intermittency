module

import LagrangianIntermittency.Provider.exit_estimate
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.exitThreshold

/-! # `exit_estimate`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:521-534`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Proposition 4.5 (`01-statements.tex:521–531`). `C_ex ≥ 1`, `c_ex ∈ (0,1]` depend only on `d`; `C ≥ 1`,
`ε₀ ∈ (0, 1/4]`, `γ₁ ∈ (0, γ_SS]` and the constants `Creg, CA` of ABK's event `Q` (through which `Y_i(ε₀)` is
defined) depend only on `d` and `c*`. (a) `Ξ_i(z) ≥ 1` (it has no cutoff argument), its law does not depend on
`z`, and it has the tail and moments `e.exit.threshold`. (b) For `i ≥ n` and `z`, almost surely, for both
signs, every `t ∈ (0, τ_n]` with `3^{2(i−n)} τ_n ≥ C_ex Ξ_i(z) t` and every `x ∈ z + □̄_{i−1}`:
`𝖯^x_{±ω}[T(z + □_i) ≤ t] ≤ exp(−c_ex 3^{2(i−n)} τ_n / t)` (`e.exit`). -/
theorem exit_estimate (d : ℕ) (hd : 2 ≤ d) :
    ∃ Cex cex : ℝ, 1 ≤ Cex ∧ 0 < cex ∧ cex ≤ 1 ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C ε₀ γ₁ Creg CA : ℝ, 1 ≤ C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let Ξ : ℤ → Vec d → (ℤ → ShellField d) → ℝ := fun i z ↦ exitThreshold M Creg CA ε₀ i z
      (∀ (i : ℤ) (z : Vec d),
        (∀ ω, 1 ≤ Ξ i z ω) ∧ AEMeasurable (Ξ i z) M.P.toMeasure ∧
        (∀ z' : Vec d, IdentDistrib (Ξ i z) (Ξ i z') M.P.toMeasure M.P.toMeasure) ∧
        (∀ s : ℝ, 3 ≤ s → M.P.toMeasure {ω | s < Ξ i z ω} ≤
          ENNReal.ofReal (2 * Real.exp (-(s / (C * γ * |Real.log γ| ^ 6))))) ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ (C * γ * |Real.log γ| ^ 6)⁻¹ →
          ∫⁻ ω, ENNReal.ofReal (Ξ i z ω ^ q) ∂M.P.toMeasure ≤ ENNReal.ofReal ((5 : ℝ) ^ q)) ∧
      ∀ m n : ℤ, n + 2 ≤ m → ∀ i : ℤ, n ≤ i → ∀ z : Vec d,
        ∀ᵐ ω ∂M.P.toMeasure,
          ∀ ω' ∈ ({ω, ShellField.negateSequence ω} : Set (ℤ → ShellField d)),
          ∀ t : ℝ, 0 < t → t ≤ diffusiveTime M n →
            Cex * Ξ i z ω * t ≤ (3 : ℝ) ^ (2 * (i - n)) * diffusiveTime M n →
          ∀ x ∈ closure (cube z (i - 1)),
            (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure
                {p | ContinuousPath.exitTime (cube z i) p ≤ ENNReal.ofReal t} ≤
              ENNReal.ofReal (Real.exp (-(cex * ((3 : ℝ) ^ (2 * (i - n)) * diffusiveTime M n / t)))) :=
  by exact LagrangianIntermittency.Provider.exit_estimate d hd

end

end LagrangianIntermittency
