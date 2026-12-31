module

import LagrangianIntermittency.Provider.quenchedExponent_range
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import LagrangianIntermittency.Frozen.Defs.quenchedExponent

/-! # `quenchedExponent_range`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:308-326`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Theorem 3.15(b) (`01-statements.tex:316–326`): for every unit `ξ`, almost surely, `e.H.range` for
`2 ≤ p ≤ c(γh)^{−1/2}` and every `n` with `ϱ_{n+2} ≤ C_mol/h`, and, if `p_* = c(γh)^{−1/2} ≥ 2`, `e.H.beyond`
for every `p ≥ p_*` (one almost-sure event: the source's intersection with the event of (a)). -/
theorem quenchedExponent_range (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Creg γSS c : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γSS → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := c * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ᵐ ω ∂M.P.toMeasure,
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
          ((p - γ * growthExponent d p * (1 + C / (h * Real.log 3)) : ℝ) : EReal) ≤
            quenchedExponent M p n ξ ω) ∧
        (2 ≤ pstar → ∀ p : ℝ, pstar ≤ p → ∀ n : ℤ,
          molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
          (((1 - Creg * Real.sqrt γ) * (p - pstar) + pstar -
              γ * growthExponent d pstar * (1 + C / (h * Real.log 3)) : ℝ) : EReal) ≤
            quenchedExponent M p n ξ ω) :=
  by exact LagrangianIntermittency.Provider.quenchedExponent_range d hd cstar hcstar κ hκ

end

end LagrangianIntermittency
