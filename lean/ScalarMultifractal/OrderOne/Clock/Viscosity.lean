module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import Mathlib.Topology.Instances.Real.Lemmas
import IntermittentField.Frozen.abs_log_sigmaBar_div_sub_height_le
import IntermittentField.Frozen.exp_two_mul_height_and_bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The clocks at small viscosity: the molecular ratio and the effective diffusivities

At fixed scales `ϱ_l → 0` as `ν ↓ 0`, and the clock `log (σ̄_m / σ̄_n)` differs from the depth
`γ (m - n - 2) log 3` by a bounded amount, up to `½ log (1 + ϱ_{n+2})` (`sections/06-pressure.tex:57`, and Step 3 of
the proof of `t.path.fixed` in `sections/12-paths.tex`).
-/

public section

open Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.OrderOne.Clock

/-- `ϱ_l(ν) → 0` as `ν ↓ 0`, along the filter of the limits at zero viscosity. -/
theorem tendsto_molecularRatio_nu (γ cstar : ℝ) (l : ℤ) :
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ molecularRatio ν.1 γ cstar l) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ x ^ 2 * γ / (cstar * (3 : ℝ) ^ (2 * γ * l))) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact h.comp (tendsto_comap.mono_right nhdsWithin_le_nhds)

/-- The clock of the effective diffusivities against the depth, for every `ν > 0`. -/
theorem exists_log_sigmaBar_div_sub_depth_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ n m : ℤ, n + 2 ≤ m →
        |Real.log (sigmaBar M m / sigmaBar M n) - γ * (m - n - 2) * Real.log 3| ≤
          C * Real.sqrt γ * |Real.log γ| + 2 * γ * Real.log 3 +
            1 / 2 * Real.log (1 + molecularRatio M.nu γ cstar (n + 2)) := by
  obtain ⟨γ₀, C, hγ₀, H⟩ := abs_log_sigmaBar_div_sub_height_le d hd cstar hcstar
  refine ⟨min γ₀ (1 / 4), C, lt_min hγ₀ (by norm_num), fun γ hγ hle M hM hrot n m hm ↦ ?_⟩
  have h₁ := H γ hγ (hle.trans (min_le_left _ _)) M hM hrot n m hm
  obtain ⟨-, h₂, h₃⟩ := exp_two_mul_height_and_bounds cstar hcstar γ ⟨hγ, hle.trans (min_le_right _ _)⟩
    M.nu M.nu_pos.le n m (by omega)
  have h₂ := (le_max_right _ _).trans h₂
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂, h₃]

end ScalarMultifractal.OrderOne.Clock
