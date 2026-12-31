module

import IntermittentField.Provider.height_pairScale_ge_min
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.pairScale

/-! # `height_pairScale_ge_min`

Source: *The intermittent field*, `sections/01-statements.tex:70-87`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Lemma 2.4(2), `e.height.ultra`: the approximate ultrametric inequality. -/
theorem height_pairScale_ge_min (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (ν : ℝ) (hν : 0 ≤ ν) (m : ℤ) (x₁ x₂ x₃ : Vec d)
    (hx₁ : x₁ ∈ cube 0 (m - 2)) (hx₂ : x₂ ∈ cube 0 (m - 2)) (hx₃ : x₃ ∈ cube 0 (m - 2))
    (n₁ n₂ n₃ : ℤ) (hn₁ : n₁ ≤ m - 2) (hn₂ : n₂ ≤ m - 2) (hn₃ : n₃ ≤ m - 2) :
    min (height ν γ cstar m (pairScale m x₁ x₂ n₁ n₂))
        (height ν γ cstar m (pairScale m x₂ x₃ n₂ n₃)) - γ * Real.log 3 ≤
      height ν γ cstar m (pairScale m x₁ x₃ n₁ n₃) :=
  by exact IntermittentField.Provider.height_pairScale_ge_min cstar hcstar γ hγ ν hν m x₁ x₂ x₃ hx₁ hx₂ hx₃ n₁ n₂ n₃ hn₁ hn₂ hn₃

end

end IntermittentField
