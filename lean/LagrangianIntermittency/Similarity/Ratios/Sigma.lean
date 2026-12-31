module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import IntermittentField.Frozen.abs_log_sigmaBar_div_sub_height_le
import IntermittentField.Frozen.exp_two_mul_height_and_bounds

/-!
# Two scales of `σ̄`

For `γ` small, `σ̄_{n+2} ≤ K σ̄_n` with `K` depending only on `d` and `c_*`: *The intermittent field*'s
`(e.height.id)` gives `H ≤ 0` at `m = n + 2`, and `(e.height.sigma)` bounds `log (σ̄_{n+2}/σ̄_n) - H`
(the threshold of *Lagrangian intermittency*'s proof of Proposition 3.10, `04:50`).
-/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

theorem liratio_sigmaBar_succ_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ K γ₀ : ℝ, 1 ≤ K ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ n : ℤ,
      sigmaBar M (n + 2) ≤ K * sigmaBar M n := by
  obtain ⟨γ₀, C, hγ₀, H⟩ := abs_log_sigmaBar_div_sub_height_le d hd cstar hcstar
  refine ⟨Real.exp (2 * |C| + 2 * Real.log 3) ⊔ 1, min γ₀ (1 / 4), le_max_right _ _,
    lt_min hγ₀ (by norm_num), fun γ hγ hγc M hM hRot n ↦ ?_⟩
  have hγ1 : γ ≤ 1 / 4 := hγc.trans (min_le_right _ _)
  have h1 := H γ hγ (hγc.trans (min_le_left _ _)) M hM hRot n (n + 2) le_rfl
  have hh := (exp_two_mul_height_and_bounds cstar hcstar γ ⟨hγ, hγ1⟩ M.nu M.nu_pos.le n (n + 2)
    (by omega)).2.2
  simp only [Int.cast_add, Int.cast_ofNat, add_sub_cancel_left, sub_self, mul_zero, zero_mul] at hh
  have hs : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hs2 : 0 < sigmaBar M (n + 2) := (Annealed.sigmaBar M (n + 2)).2
  -- `√γ |log γ| ≤ 2`
  have hlog : Real.sqrt γ * |Real.log γ| ≤ 2 := by
    have hl : Real.log γ ≤ 0 := Real.log_nonpos hγ.le (by linarith)
    rw [abs_of_nonpos hl, ← Real.log_inv]
    have := Real.log_le_rpow_div (x := γ⁻¹) (inv_nonneg.2 hγ.le) (ε := 1 / 2) (by norm_num)
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hγ.le] at *
    have h2 : γ ^ (1 / 2 : ℝ) * (γ ^ (1 / 2 : ℝ))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hγ _).ne'
    calc γ ^ (1 / 2 : ℝ) * Real.log γ⁻¹ ≤ γ ^ (1 / 2 : ℝ) * ((γ ^ (1 / 2 : ℝ))⁻¹ / (1 / 2)) :=
          mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hγ.le _)
      _ = 2 := by rw [mul_div_assoc', h2]; norm_num
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hCs : C * Real.sqrt γ * |Real.log γ| ≤ 2 * |C| := by
    have := mul_le_mul_of_nonneg_left hlog (abs_nonneg C)
    calc C * Real.sqrt γ * |Real.log γ| = C * (Real.sqrt γ * |Real.log γ|) := by ring
      _ ≤ |C| * (Real.sqrt γ * |Real.log γ|) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ 2 * |C| := by linarith
  have hlogle : Real.log (sigmaBar M (n + 2) / sigmaBar M n) ≤ 2 * |C| + 2 * Real.log 3 := by
    have := (abs_le.1 h1).2
    nlinarith only [this, hh, hCs, hlog3, hγ1]
  rw [← div_le_iff₀ hs]
  refine le_max_of_le_left ?_
  rwa [← Real.log_le_log_iff (div_pos hs2 hs) (Real.exp_pos _), Real.log_exp]

end LagrangianIntermittency
