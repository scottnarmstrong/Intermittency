module

public import Algsuperdiff.Section3.Provider.MultiscaleEstimate.HomogenizationInput
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Scale separation for the homogenization inputs -/

public section

namespace AZCondensed.Prelim

open Algsuperdiff.Section3.Provider.MultiscaleEstimate

/-- Proposition 3.3 (parameter choice). The dimensional integer scale separation can be fixed before the
smallness threshold for the disorder parameter. -/
theorem exists_homogenization_scale_separation (d : ℕ) :
    ∃ J : ℕ, 64 ≤ J ∧ homogenizationStepConst d ≤ (J : ℝ) / (2 * Real.log 3) ∧
      ∀ _cstar : ℝ, 0 < _cstar → ∃ C : ℝ, 0 < C ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ C⁻¹ → 8 * γ ≤ (J : ℝ)⁻¹ := by
  obtain ⟨J, hJ⟩ := exists_nat_ge (max 64 (homogenizationStepConst d * (2 * Real.log 3)))
  have h64 : 64 ≤ J := by
    exact_mod_cast (le_max_left _ _).trans hJ
  have hpos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  refine ⟨J, h64, (le_div_iff₀ (by positivity)).2 ((le_max_right _ _).trans hJ),
    fun _ _ ↦ ⟨8 * J, by positivity, fun γ _ hγ ↦ ?_⟩⟩
  calc
    8 * γ ≤ 8 * (8 * (J : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hγ (by norm_num)
    _ = (J : ℝ)⁻¹ := by rw [mul_inv]; ring

end AZCondensed.Prelim
