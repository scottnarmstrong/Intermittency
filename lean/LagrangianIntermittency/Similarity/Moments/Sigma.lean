module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Frozen.abs_log_sigmaBar_div_sub_height_le
import LagrangianIntermittency.Cubes.Equipartition.Chi
import LagrangianIntermittency.Similarity.Moments.Small

/-!
# Comparing `σ̄_m`, `σ̄_n` and `σ̄_{n+3}` (Theorem 3.9, Step 0, `04-similarity.tex:22`)

For `γ` small, `|log(σ̄_m/σ̄_n) - H_m(n)| ≤ 1` and `σ̄_{n+3} ≤ e σ̄_n`.
-/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

theorem limomA_sigma (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
    IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ n m : ℤ, n + 2 ≤ m →
        |Real.log (sigmaBar M m / sigmaBar M n) - height M.nu γ cstar m n| ≤ 1) ∧
      ∀ n : ℤ, sigmaBar M (n + 3) ≤ Real.exp 1 * sigmaBar M n := by
  obtain ⟨γσ, Cσ, hγσ, hσ⟩ := abs_log_sigmaBar_div_sub_height_le d hd cstar hcstar
  obtain ⟨Cχ, γχ, hγχ, hγχ4, hχ⟩ := liequi_abs_log_chi_le d hd cstar hcstar
  obtain ⟨γs, hγs, hs⟩ := limomA_small_chi (max Cσ Cχ)
  refine ⟨min γσ (min γχ γs), lt_min hγσ (lt_min hγχ hγs),
    (min_le_right _ _).trans ((min_le_left _ _).trans hγχ4), fun γ hγ hγc M hM hRot ↦ ⟨?_, ?_⟩⟩
  · intro n m hnm
    have h1 := hσ γ hγ (hγc.trans (min_le_left _ _)) M hM hRot n m hnm
    have h2 := hs γ hγ (hγc.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hl3 : 0 ≤ γ * Real.log 3 := mul_nonneg hγ.le (Real.log_nonneg (by norm_num))
    have hC : Cσ * Real.sqrt γ * |Real.log γ| ≤ max Cσ Cχ * Real.sqrt γ * |Real.log γ| := by
      gcongr; exact le_max_left _ _
    linarith
  · intro n
    have h1 := hχ γ hγ (hγc.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM hRot 3 (n + 3)
      (by norm_num)
    have h2 := hs γ hγ (hγc.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hC : Cχ * Real.sqrt γ * |Real.log γ| ≤ max Cσ Cχ * Real.sqrt γ * |Real.log γ| := by
      gcongr; exact le_max_right _ _
    have e : (n + 3 : ℤ) - ((3 : ℕ) : ℤ) = n := by push_cast; ring
    rw [e] at h1
    have h3 : -1 ≤ Real.log (sigmaBar M n / sigmaBar M (n + 3)) := by
      have := (abs_le.1 h1).1
      push_cast at this
      linarith
    have hn : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
    have hn3 : 0 < sigmaBar M (n + 3) := (Annealed.sigmaBar M (n + 3)).2
    have h4 : Real.exp (-1) ≤ sigmaBar M n / sigmaBar M (n + 3) := by
      rw [← Real.exp_log (div_pos hn hn3)]; exact Real.exp_le_exp.2 h3
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1), div_mul_eq_mul_div,
      le_div_iff₀ hn3] at h4
    linarith

end LagrangianIntermittency
