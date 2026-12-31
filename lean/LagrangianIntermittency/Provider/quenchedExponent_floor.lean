module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.growthExponent
public import LagrangianIntermittency.Frozen.Defs.quenchedExponent
import LagrangianIntermittency.Floor.Exponents.Quenched

/-! Proof of `LagrangianIntermittency.quenchedExponent_floor` (Theorem 3.15(a), `sections/06-floor.tex:51-61`):
`lifloor_quenched` (Borel–Cantelli for `Z_m(α₀)`, (e.floor.max), (e.floor.count)). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Theorem 3.15(a) (`01-statements.tex:311–314`), `e.H.floor`, and its "in particular": almost surely, for every unit
`ξ`, every `n` and every `p > 0`, `ζ_p(n;ξ) ≥ (1 − C_reg √γ) p`, and `ζ_p(n;ξ) > p − γ A_d(p)` for
`p > 2(d+2) C_reg γ^{−1/2} − d`. -/
theorem quenchedExponent_floor (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γSS →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ n : ℤ, ∀ p : ℝ, 0 < p →
      (((1 - Creg * Real.sqrt γ) * p : ℝ) : EReal) ≤ quenchedExponent M p n ξ ω ∧
      (2 * (d + 2) * Creg * γ ^ (-(1 / 2 : ℝ)) - d < p →
        ((p - γ * growthExponent d p : ℝ) : EReal) < quenchedExponent M p n ξ ω) :=
  by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Creg, γSS, h1, h2, h3, h⟩ := lifloor_quenched d cstar hcstar.1
  exact ⟨Creg, γSS, h1, h2, h3, fun γ hγ hγγ M hM _ ↦ h γ hγ hγγ M hM⟩

end

end LagrangianIntermittency.Provider
