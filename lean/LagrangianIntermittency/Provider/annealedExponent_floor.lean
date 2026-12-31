module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.annealedExponent
import LagrangianIntermittency.Floor.Exponents.Annealed

/-! Proof of `LagrangianIntermittency.annealedExponent_floor` (Proposition 3.16, `sections/06-floor.tex:72-82`):
`lifloor_annealed` (the exponential moment of `Z_m(1-δ)`, `δ ↓ δ_*(p)`, and `g ≤ d` for `p ≥ p₀`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Proposition 3.16 (`01-statements.tex:330–336`), `e.H.annealed`: lower bounds for `ζ^ann_p(n;ξ)`. -/
theorem annealedExponent_floor (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γSS →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ n : ℤ,
      (∀ p : ℝ, 0 < p → p < 2 / (Creg * γ * Real.log 3) →
        ((p - max (Creg * Real.sqrt γ * p) (Creg * Real.log 3 / 2 * γ * p ^ 2) : ℝ) : EReal) ≤
          annealedExponent M p n ξ) ∧
      (∀ p : ℝ, (Creg * γ * Real.log 3)⁻¹ ≤ p →
        (((2 * Creg * γ * Real.log 3)⁻¹ : ℝ) : EReal) ≤ annealedExponent M p n ξ) :=
  by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Creg, γSS, h1, h2, h3, h⟩ := lifloor_annealed d cstar hcstar.1
  exact ⟨Creg, γSS, h1, h2, h3, fun γ hγ hγγ M hM _ ξ hξ n ↦ h γ hγ hγγ M hM ξ hξ n⟩

end

end LagrangianIntermittency.Provider
