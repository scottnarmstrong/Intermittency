module

import IntermittentField.Provider.exp_two_mul_height_and_bounds
public import IntermittentField.Frozen.Defs.height

/-! # `exp_two_mul_height_and_bounds`

Source: *The intermittent field*, `sections/01-statements.tex:70-87`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Lemma 2.4(1), `e.height.id`. -/
theorem exp_two_mul_height_and_bounds (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (ν : ℝ) (hν : 0 ≤ ν) (l m : ℤ) (hlm : l ≤ m - 2) :
    let t := γ * ((m : ℝ) - l - 2) * Real.log 3
    let ϱ := molecularRatio ν γ cstar (l + 2)
    Real.exp (2 * height ν γ cstar m l) = (ϱ + Real.exp (2 * t)) / (1 + ϱ) ∧
      max (t / (1 + ϱ)) (t - 1 / 2 * Real.log (1 + ϱ)) ≤ height ν γ cstar m l ∧
      height ν γ cstar m l ≤ t :=
  by exact IntermittentField.Provider.exp_two_mul_height_and_bounds cstar hcstar γ hγ ν hν l m hlm

end

end IntermittentField
