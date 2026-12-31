module

public import AZCondensed.Local.ShellB.Independence
public import AZCondensed.Frozen.Defs.sigmaBar
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
public import Algsuperdiff.Section3.Provider.Stream.ShellSum
public import Algsuperdiff.Section3.Cutoff.Control
import AZCondensed.Local.ShellA.Size
import AZCondensed.Homogenization.Inputs.Diffusivity

/-! Local diffusivity comparison and the resulting fresh-field size estimate. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal

namespace AZCondensed.Local

/-- Nearby scales have comparable diffusivities throughout the local range. -/
theorem sigmaBar_comparison_on_local_gap (d : ℕ) (hd : 2 ≤ d) (J : ℕ)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ k k' : ℤ, 0 ≤ k' - k → k' - k ≤ 3 * (J : ℤ) * blockLength γ →
      sigmaBar M k / 2 ≤ sigmaBar M k' ∧ sigmaBar M k' ≤ 4 * sigmaBar M k ∧
      ((sigmaBar M k)⁻¹ + (sigmaBar M k')⁻¹) * (3 : ℝ) ^ (γ * (k' : ℝ)) ≤
        8 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ := by
  obtain ⟨_, _, hscale⟩ := sigmaBar_scale_bounds d hd
  obtain ⟨_, δ, _, hδ, _, hscale⟩ := hscale cstar hcstar.1 hcstar.2
  have hcpos := hcstar.1
  let C₀ := max 256 (3 * (J : ℝ))
  have hC₀ : 0 < C₀ := (by norm_num : (0 : ℝ) < 256).trans_le (le_max_left _ _)
  have hCJ : 3 * (J : ℝ) ≤ C₀ := le_max_right _ _
  refine ⟨C₀, le_rfl, min δ C₀⁻¹, lt_min hδ (inv_pos.mpr hC₀), min_le_right _ _, ?_⟩
  intro γ hγ hγ₀ p hp hph M hM hrot k k' hkk' hgap
  have hk : k ≤ k' := sub_nonneg.mp hkk'
  have hg : γ * ((k' - k : ℤ) : ℝ) ≤ 1 / 2 := by
    have hh : 0 ≤ (blockLength γ : ℝ) := by
      exact_mod_cast Int.ceil_nonneg (by positivity : 0 ≤ (3 / 4 : ℝ) * |Real.logb 3 γ|)
    have hgap' : ((k' - k : ℤ) : ℝ) ≤ 3 * (J : ℝ) * blockLength γ := by
      exact_mod_cast hgap
    have hhγ : 0 ≤ γ * (blockLength γ : ℝ) := mul_nonneg hγ.le hh
    have hp2 : 2 ≤ p ^ 2 := by nlinarith only [hp, sq_nonneg (p - 2)]
    have hb : (p ^ 2 * γ * blockLength γ) * C₀ ≤ 1 := by
      rw [mul_comm]
      exact (le_inv_mul_iff₀ hC₀).mp (by simpa only [mul_one] using hph)
    calc
      _ ≤ C₀ * (γ * blockLength γ) := by
        calc
          _ ≤ γ * (3 * (J : ℝ) * blockLength γ) :=
            mul_le_mul_of_nonneg_left hgap' hγ.le
          _ = (3 * (J : ℝ)) * (γ * blockLength γ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hCJ hhγ
      _ ≤ 1 / 2 := by
        have hprod := mul_le_mul_of_nonneg_right hp2 (mul_nonneg hC₀.le hhγ)
        nlinarith only [hb, hprod]
  have hpow : (3 : ℝ) ^ (γ * ((k' - k : ℤ) : ℝ)) ≤ 2 := by
    calc
      _ ≤ (3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hg
      _ = Real.sqrt 3 := (Real.sqrt_eq_rpow _).symm
      _ ≤ 2 := by simpa using Real.sqrt_le_sqrt (show (3 : ℝ) ≤ 2 ^ 2 by norm_num)
  have h := hscale γ hγ (hγ₀.trans (min_le_left _ _)) M hM hrot
  obtain ⟨hInv, hlow, hupp⟩ := h k k' hk
  have hInv' := (h k' k' le_rfl).1
  have hσ : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  refine ⟨by linarith only [hlow], ?_, ?_⟩
  · exact hupp.trans (by nlinarith only [mul_le_mul_of_nonneg_right hpow hσ.le])
  · have heq : γ * (k' : ℝ) = γ * (k : ℝ) + γ * ((k' - k : ℤ) : ℝ) := by
      push_cast
      ring
    have hfirst : (sigmaBar M k)⁻¹ * (3 : ℝ) ^ (γ * (k' : ℝ)) ≤
        (2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) * 2 := by
      rw [heq, Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← mul_assoc]
      exact mul_le_mul hInv hpow (by positivity) (by positivity)
    rw [add_mul]
    nlinarith only [hfirst, hInv', show 0 ≤ cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ by positivity]

/-- Equation (7.8). The normalized fresh derivative size has b-th moment bounded by
`C h^(3/2) √(b γ)` for every `b ≥ 1`. -/
theorem freshShellDerivativeNorm_moment_le (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C C₀ γ₀ : ℝ, 0 < C ∧ max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (L m : ℤ), L < m → m - L ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ b : ℝ, 1 ≤ b →
      (∫⁻ ω, ENNReal.ofReal (freshShellDerivativeNorm M z L m ω) ^ b ∂M.P.toMeasure) ^
        (1 / b) ≤
        ENNReal.ofReal (C * (blockLength γ : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (b * γ)) := by
  exact freshShellDerivativeNorm_moment_le_of_inputs d hd J hJ cstar hcstar
    (sigmaBar_comparison_on_local_gap d hd J cstar hcstar)

end AZCondensed.Local
