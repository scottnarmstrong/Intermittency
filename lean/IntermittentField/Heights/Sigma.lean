module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.profile
import AnomalousScaling.Prelim.HomogModel.Diffusivity

/-! # The comparison `σ̄_m ≈ S_m` (2.3), shared by two proofs

`sections/01-statements.tex:24-26`: AZ's `effectiveDiffusivity_comparisons`, first clause, with
`C := Cd * cstar⁻²` and `γ₀ := Cd⁻¹¹⁰ cstar¹⁰`. Two proofs use it; the statement adds only `2 ≤ d`
and rotation invariance. -/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

theorem exists_abs_sigmaBar_sub_profile_le (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ m : ℤ,
      |sigmaBar M m - profile M.nu γ cstar m| ≤
        C * Real.sqrt γ * |Real.log γ| * sigmaBar M m := by
  obtain ⟨Cd, hCd, h⟩ := AnomalousScaling.Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨_, _, h⟩ := h cstar hcstar
  exact ⟨Cd⁻¹ ^ 10 * cstar ^ 10, Cd * cstar⁻¹ ^ 2, by positivity,
    fun γ _ hγ₀ M hM m ↦ (h γ M hM).1 hγ₀ m⟩

end IntermittentField
