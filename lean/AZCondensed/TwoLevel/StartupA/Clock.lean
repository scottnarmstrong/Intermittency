module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.molecularRatio
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! # The initial observation moment and the logarithmic clock

Adapted from `AnomalousScaling/Ext/Increment/FirstBounds.lean`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Startup

private theorem startup_log_sub_le {t s : ℝ} (ht : 1 / 2 ≤ t) (hs : 1 / 2 ≤ s) :
    |Real.log t - Real.log s| ≤ 2 * |t - s| := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ht0 hs0)
  rw [Real.log_div ht0.ne' hs0.ne', div_sub_one hs0.ne'] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hs0 ht0)
  rw [Real.log_div hs0.ne' ht0.ne', div_sub_one ht0.ne'] at h₂
  have h₁' : (t - s) / s ≤ 2 * |t - s| := by
    rw [div_le_iff₀ hs0]
    nlinarith only [le_abs_self (t - s), mul_nonneg (abs_nonneg (t - s))
      (show 0 ≤ 2 * s - 1 by linarith)]
  have h₂' : (s - t) / t ≤ 2 * |t - s| := by
    rw [div_le_iff₀ ht0]
    nlinarith only [neg_le_abs (t - s), mul_nonneg (abs_nonneg (t - s))
      (show 0 ≤ 2 * t - 1 by linarith)]
  exact abs_le.2 ⟨by linarith only [h₂.trans h₂'], h₁.trans h₁'⟩

/-- Equation (7.36). The base-scale observation moment is at least one half. -/
theorem startup_base_lower_of_inputs (d : ℕ) (J : ℕ) (cstar : ℝ)
    (e_obs_base_comparison :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
          let S := observationMoment M n e' obs p (n + 2) 0
          S < ⊤ ∧ |S.toReal - 1| ≤ C * p * Real.sqrt γ ∧ C * p * Real.sqrt γ ≤ 1 / 2) :
    ∃ C₀ γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
        (1 / 2 : ℝ≥0∞) ≤ observationMoment M n e' obs p (n + 2) 0 ∧
          observationMoment M n e' obs p (n + 2) 0 < ⊤ := by
  obtain ⟨C₀, C, γ₀, hC₀, _, hγ₀, hγ₀', h⟩ := e_obs_base_comparison
  refine ⟨C₀, γ₀, hC₀, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγ' p hp hrange M hM hR n e' he' obs
  obtain ⟨hfin, hbound, hsmall⟩ := h γ hγ hγ' p hp hrange M hM hR n e' he' obs
  have hlo := (abs_le.mp (hbound.trans hsmall)).1
  refine ⟨?_, hfin⟩
  rw [← ENNReal.ofReal_toReal hfin.ne]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← hhalf]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Equation (7.37). The positive observation moment is close on the logarithmic scale to the fresh
multiplier clock. -/
theorem startup_short_clock_of_inputs (d : ℕ) (J : ℕ) (cstar : ℝ)
    (e_obs_base_comparison :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
          let S := observationMoment M n e' obs p (n + 2) 0
          S < ⊤ ∧ |S.toReal - 1| ≤ C * p * Real.sqrt γ ∧ C * p * Real.sqrt γ ≤ 1 / 2)
    (e_obs_multiplier :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, 1 ≤ g → (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    let S := observationMoment M n e' obs p (n + 2 + g) 0
    S < ⊤ ∧ |S.toReal - (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ))| ≤
      C * p * Real.sqrt γ + C * p ^ 2 * γ ∧
      C * p * Real.sqrt γ + C * p ^ 2 * γ ≤ (2 * C) * p * Real.sqrt γ)
    (l_g_startup_positive :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
      let S := observationMoment M n e' obs p (n + 2 + g) 0
      let F := (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ))
      S < ⊤ ∧ F - C * p * Real.sqrt γ ≤ S.toReal ∧
        1 - C / Real.sqrt (blockLength γ : ℝ) ≤ F - C * p * Real.sqrt γ ∧
        1 / 2 ≤ 1 - C / Real.sqrt (blockLength γ : ℝ)) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
      let S := observationMoment M n e' obs p (n + 2 + g) 0
      0 < S ∧ S < ⊤ ∧
        |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (g : ℝ)| ≤
          C * p * Real.sqrt γ := by
  obtain ⟨B₀, B, β, hB₀, hB, hβ, _, hb⟩ := e_obs_base_comparison
  obtain ⟨D₀, hD₀, hd⟩ := e_obs_multiplier
  obtain ⟨E₀, hE₀, he⟩ := l_g_startup_positive
  let C₀ := max B₀ (max D₀ E₀)
  have hBpos : 0 < B₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB₀)
  have hDpos : 0 < D₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hD₀)
  have hEpos : 0 < E₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hE₀)
  have hCB : C₀⁻¹ ≤ B₀⁻¹ := inv_anti₀ hBpos (le_max_left _ _)
  have hCD : C₀⁻¹ ≤ D₀⁻¹ := inv_anti₀ hDpos ((le_max_left _ _).trans (le_max_right _ _))
  have hCE : C₀⁻¹ ≤ E₀⁻¹ := inv_anti₀ hEpos ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C₀, hB₀.trans (le_max_left _ _), ?_⟩
  intro lam hlam
  obtain ⟨D, δ, hD, hδ, _, hd⟩ := hd lam hlam
  obtain ⟨_, ε, _, hε, _, he⟩ := he lam hlam
  let γ₀ := min C₀⁻¹ (min β (min δ ε))
  have hCpos : 0 < C₀ := hBpos.trans_le (le_max_left _ _)
  refine ⟨2 * max B (2 * D), γ₀, by linarith only [hB, le_max_left B (2 * D)],
    lt_min (inv_pos.mpr hCpos) (lt_min hβ (lt_min hδ hε)), min_le_left _ _, ?_⟩
  intro γ hγ hγ' p hp hrange M hM hR n e' hunit obs g hg hratio S
  have hh := hγ'.trans (min_le_right _ _)
  have hβ' := hh.trans (min_le_left _ _)
  have hδε := hh.trans (min_le_right _ _)
  have hδ' := hδε.trans (min_le_left _ _)
  have hε' := hδε.trans (min_le_right _ _)
  obtain ⟨hfin, hfirst, hsecond, hthird⟩ := he γ hγ hε' p hp
    (hrange.trans hCE) M hM hR n e' hunit obs g hg hratio
  change S < ⊤ at hfin
  have hS : 1 / 2 ≤ S.toReal := hthird.trans (hsecond.trans hfirst)
  have hG : 0 ≤ growthExponent d p * γ * (g : ℝ) := by
    unfold growthExponent
    positivity
  have hpow : 1 ≤ (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ)) :=
    Real.one_le_rpow (by norm_num) hG
  have hcmp : |S.toReal - (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ))| ≤
      max B (2 * D) * p * Real.sqrt γ := by
    by_cases hz : g = 0
    · subst g
      have hh := (hb γ hγ hβ' p hp (hrange.trans hCB) M hM hR n e' hunit obs).2.1
      simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, add_zero, S]
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (Real.sqrt_nonneg _))
    · obtain ⟨_, hmid, hlast⟩ := hd γ hγ hδ' p hp (hrange.trans hCD) M hM hR n e' hunit obs g
        (by omega) hg hratio
      exact (hmid.trans hlast).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) (Real.sqrt_nonneg _))
  refine ⟨(ENNReal.toReal_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hS)).1, hfin, ?_⟩
  have hl := startup_log_sub_le hS ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hpow)
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at hl
  have hclock : growthExponent d p * γ * (g : ℝ) * Real.log 3 =
      Real.log 3 * growthExponent d p * γ * (g : ℝ) := by ring
  rw [hclock] at hl
  exact hl.trans (by linarith only [hcmp])

end AZCondensed.Startup
