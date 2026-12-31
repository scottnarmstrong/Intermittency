module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.sigmaBar
public import AZCondensed.Frozen.Defs.blockLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Diffusivity comparisons over the local range. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AZCondensed

/-- Equation (7.2). The diffusivities on the two scales and their scaled reciprocals satisfy the
explicit local comparison bounds. -/
theorem sigmaBar_comparison_of_local_gap_of_inputs (d : ℕ) (hd : 2 ≤ d)
    (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (diffusivity :
      2 ≤ d → ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ l l' : ℤ, l ≤ l' →
        (sigmaBar M l)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤
          2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ ∧
        (1 / 2 : ℝ) * sigmaBar M l ≤ sigmaBar M l' ∧
        sigmaBar M l' ≤ 2 * (3 : ℝ) ^ (γ * ((l' - l : ℤ) : ℝ)) * sigmaBar M l) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ k k' : ℤ, 0 ≤ k' - k → k' - k ≤ 3 * (J : ℤ) * blockLength γ →
      sigmaBar M k / 2 ≤ sigmaBar M k' ∧ sigmaBar M k' ≤ 4 * sigmaBar M k ∧
      ((sigmaBar M k)⁻¹ + (sigmaBar M k')⁻¹) * (3 : ℝ) ^ (γ * (k' : ℝ)) ≤
        8 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ := by
  obtain ⟨_, _, H⟩ := diffusivity hd
  obtain ⟨_, δ, _, hδ, _, H⟩ := H cstar hcstar.1 hcstar.2
  let C₀ : ℝ := max 256 (3 * (J : ℝ))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C₀, le_rfl, min δ C₀⁻¹, lt_min hδ (inv_pos.mpr hC₀), min_le_right _ _, ?_⟩
  intro γ hγ hsmall p hp hr M hM hR k k' hlo hhi
  have hsmall' : γ ≤ δ := hsmall.trans (min_le_left _ _)
  have hk : k ≤ k' := by omega
  obtain ⟨hInv, hLo, hHi⟩ := H γ hγ hsmall' M hM hR k k' hk
  have hInv' := (H γ hγ hsmall' M hM hR k' k' le_rfl).1
  have hh : 0 ≤ (blockLength γ : ℝ) := Int.cast_nonneg (Int.ceil_nonneg (by positivity))
  have hg : γ * (blockLength γ : ℝ) ≤ C₀⁻¹ / 4 := by
    have hpp : 4 ≤ p ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpp (mul_nonneg hγ.le hh)
    nlinarith only [hmul, hr]
  have hJ' : (3 * (J : ℝ)) * C₀⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hC₀]
    exact le_max_right (256 : ℝ) _
  have he : γ * ((k' - k : ℤ) : ℝ) ≤ 1 / 2 := by
    have hhi' : ((k' - k : ℤ) : ℝ) ≤ 3 * (J : ℝ) * (blockLength γ : ℝ) := by
      exact_mod_cast hhi
    calc
      _ ≤ γ * (3 * (J : ℝ) * (blockLength γ : ℝ)) :=
        mul_le_mul_of_nonneg_left hhi' hγ.le
      _ = (3 * (J : ℝ)) * (γ * (blockLength γ : ℝ)) := by ring
      _ ≤ (3 * (J : ℝ)) * (C₀⁻¹ / 4) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ 1 / 2 := by linarith only [hJ']
  have hpow : (3 : ℝ) ^ (γ * ((k' - k : ℤ) : ℝ)) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he).trans (by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩)
  have hσ : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  refine ⟨by linarith only [hLo], hHi.trans ?_, ?_⟩
  · have hh' := mul_le_mul_of_nonneg_right hpow hσ.le
    linarith only [hh']
  · let Q := 2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ
    have hc : 0 < cstar := hcstar.1
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hprod : (sigmaBar M k)⁻¹ * (3 : ℝ) ^ (γ * (k' : ℝ)) ≤ 2 * Q := by
      have hex : γ * (k' : ℝ) = γ * (k : ℝ) + γ * ((k' - k : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hex, Real.rpow_add (by norm_num), ← mul_assoc]
      calc
        _ ≤ Q * 2 := mul_le_mul hInv hpow (by positivity) hQ
        _ = _ := mul_comm _ _
    rw [add_mul]
    change _ ≤ 8 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ
    linarith only [hprod, hInv', hQ, show Q = 2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ from rfl]

end AZCondensed
