module

import LagrangianIntermittency.Provider.pointwiseGradMoment_peclet
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import LagrangianIntermittency.Frozen.Defs.pecletNumber
public import LagrangianIntermittency.Frozen.Defs.pointwiseGradMoment

/-! # `pointwiseGradMoment_peclet`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:280-288`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Theorem 3.13 (`01-statements.tex:280–288`), `e.G`: `G_p(m) ≍ Pe_m^{A_d(p)(1 ± C/h)}` for `Pe_m ≥ C₀`. -/
theorem pointwiseGradMoment_peclet (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cG C C₀ γ₁ : ℝ, 0 < cG ∧ cG ≤ 1 ∧ 1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < γ₁ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ p : ℝ, 2 ≤ p → p ≤ cG * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∃ cγp Cγp : ℝ, 0 < cγp ∧ cγp ≤ Cγp ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, C₀ ≤ pecletNumber M m →
      ENNReal.ofReal (cγp * pecletNumber M m ^ (growthExponent d p * (1 - C / blockLength κ γ))) ≤
          pointwiseGradMoment M p m ∧
        pointwiseGradMoment M p m ≤
          ENNReal.ofReal (Cγp * pecletNumber M m ^ (growthExponent d p * (1 + C / blockLength κ γ))) :=
  by exact LagrangianIntermittency.Provider.pointwiseGradMoment_peclet d hd cstar hcstar κ hκ

end

end LagrangianIntermittency
