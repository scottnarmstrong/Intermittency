module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.profile
import IntermittentField.Heights.Sigma

/-! Proof of the theorem `IntermittentField.abs_sigmaBar_sub_profile_le`
(`sections/01-statements.tex:24-26`): `IntermittentField.exists_abs_sigmaBar_sub_profile_le` (AZ's
`effectiveDiffusivity_comparisons`, first clause), which does not use `2 ≤ d`, `c* ≤ 3/2` or
rotation invariance. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem abs_sigmaBar_sub_profile_le (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ m : ℤ,
      |sigmaBar M m - profile M.nu γ cstar m| ≤
        C * Real.sqrt γ * |Real.log γ| * sigmaBar M m := by
  obtain ⟨γ₀, C, h0, h⟩ := exists_abs_sigmaBar_sub_profile_le d cstar hcstar.1
  exact ⟨γ₀, C, h0, fun γ hγ hγ₀ M hM _ m ↦ h γ hγ hγ₀ M hM m⟩

end IntermittentField.Provider
