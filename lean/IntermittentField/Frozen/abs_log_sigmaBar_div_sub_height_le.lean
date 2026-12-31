module

import IntermittentField.Provider.abs_log_sigmaBar_div_sub_height_le
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.height

/-! # `abs_log_sigmaBar_div_sub_height_le`

Source: *The intermittent field*, `sections/01-statements.tex:70-87`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Lemma 2.4(3), `e.height.sigma`. -/
theorem abs_log_sigmaBar_div_sub_height_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m →
      |Real.log (sigmaBar M m / sigmaBar M n) - height M.nu γ cstar m n| ≤
        C * Real.sqrt γ * |Real.log γ| + 2 * γ * Real.log 3 :=
  by exact IntermittentField.Provider.abs_log_sigmaBar_div_sub_height_le d hd cstar hcstar

end

end IntermittentField
