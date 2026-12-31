module

import LagrangianIntermittency.Provider.annealedExponent_floor
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.annealedExponent

/-! # `annealedExponent_floor`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:330-336`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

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
  by exact LagrangianIntermittency.Provider.annealedExponent_floor d hd cstar hcstar

end

end LagrangianIntermittency
