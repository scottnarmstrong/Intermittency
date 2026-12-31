module

import IntermittentField.Provider.abs_sigmaBar_sub_profile_le
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.profile

/-! # `abs_sigmaBar_sub_profile_le`

Source: *The intermittent field*, `sections/01-statements.tex:24-26`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Equation (2.3), `e.model.sigma` (AZ (1.2)): `|σ̄_m − S_m| ≤ C √γ |log γ| σ̄_m`. -/
theorem abs_sigmaBar_sub_profile_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ m : ℤ,
      |sigmaBar M m - profile M.nu γ cstar m| ≤
        C * Real.sqrt γ * |Real.log γ| * sigmaBar M m :=
  by exact IntermittentField.Provider.abs_sigmaBar_sub_profile_le d hd cstar hcstar

end

end IntermittentField
