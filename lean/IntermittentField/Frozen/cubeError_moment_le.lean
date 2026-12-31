module

import IntermittentField.Provider.cubeError_moment_le
public import IntermittentField.Frozen.Defs.cubeError

/-! # `cubeError_moment_le`

Source: *The intermittent field*, `sections/05-dissipation.tex:31-40`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Lemma 8.2, (8.3) `e.osc.moments`. -/
theorem cubeError_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C c γ₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (x : Vec d) (l : ℤ), l ≤ m → ∀ r : ℝ, 1 ≤ r → r ≤ c / γ →
      eLpNorm (fun ω ↦ cubeError M m x l (1 / 32) ω) (ENNReal.ofReal r) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt (r * γ)) :=
  by exact IntermittentField.Provider.cubeError_moment_le d hd cstar hcstar κ hκ

end

end IntermittentField
