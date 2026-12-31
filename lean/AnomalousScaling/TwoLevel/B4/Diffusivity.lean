module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.blockLength
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Root.Defs.Sigma

/-!
# Diffusivity factors for Step 4

A single comparison scale is used on all three chains. The shell
amplitudes and drift normalization use the diffusivity bounds over the
whole configuration.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root

namespace AnomalousScaling.TwoLevel

/-- Diffusivity ratios and shell amplitudes on the configuration span.
The lower bound on the block length makes the split at scale `L - 5`
valid in the bound on the three chains. -/
theorem exists_twoRem_diffusivity_bounds (d Nstar : ℕ) {cstar κ : ℝ} (hcstar : 0 < cstar)
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256) ∧
      ∀ (M : ABKModel d), IsShellModel M M.gamma cstar → M.gamma ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ M.gamma →
      6 ≤ h ∧ M.gamma * (h : ℝ) ^ 2 ≤ 1 ∧
      ∀ (c k : ℤ), c ≤ k → k - c ≤ (Nstar : ℤ) * h →
        (sigmaBar M c)⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ)) ≤ C * Real.sqrt M.gamma ∧
        sigmaBar M k / sigmaBar M c ≤ C ∧
        |1 - sigmaBar M c / sigmaBar M k| ≤ C * M.gamma * (h : ℝ) ^ 2 := by
  obtain ⟨_, γ₁, _, hγ₁, H₁⟩ := sigmaBar_root_bounds d hcstar
  obtain ⟨C₂, γ₂, hC₂, hγ₂, H₂⟩ := sigmaBar_root_defect_le d hcstar hκ.1 hκ.2 Nstar
  obtain ⟨γ₃, hγ₃, hγ₃', H₃⟩ := Range.exists_block_length_threshold hκ.1 6
    (a := 1) one_pos 2 (c' := 1) one_pos
  let C := max (1 + C₂) (2 * (Real.sqrt cstar)⁻¹ * (3 : ℝ) ^ (Nstar : ℝ))
  have hC : 1 ≤ C := (le_add_of_nonneg_right (zero_le_one.trans hC₂)).trans (le_max_left _ _)
  let γ₀ := min γ₁ (min γ₂ γ₃)
  refine ⟨C, γ₀, hC, ⟨lt_min hγ₁ (lt_min hγ₂ hγ₃),
    (min_le_right _ _).trans ((min_le_right _ _).trans hγ₃')⟩, ?_⟩
  intro M hM hγ h hh
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hγ3 := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ⟨hh₆, hγh⟩ := H₃ M.gamma hγ0 hγ3 h hh
  rw [Real.rpow_one, Real.rpow_two] at hγh
  have hh1 : (1 : ℝ) ≤ h := (by norm_num : (1 : ℝ) ≤ 6).trans hh₆
  have hγh' : M.gamma * (h : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hh1 two_ne_zero) hγ0.le).trans hγh
  refine ⟨by exact_mod_cast hh₆, hγh, fun c k hck hspan ↦ ?_⟩
  have hspan₂ : k - c ≤ 2 * (Nstar : ℤ) * h := by
    have H : (0 : ℤ) ≤ (Nstar : ℤ) * h := by positivity
    linarith only [hspan, H, show 2 * (Nstar : ℤ) * h = 2 * ((Nstar : ℤ) * h) by ring]
  have H := H₂ M hM.2.1 (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) h hh c k hck hspan₂
  have hC₂C : C₂ ≤ C := (le_add_of_nonneg_left zero_le_one).trans (le_max_left _ _)
  constructor
  · have hspanR : (k : ℝ) - c ≤ (Nstar : ℝ) * h := by exact_mod_cast hspan
    have hpow : (3 : ℝ) ^ (M.gamma * ((k : ℝ) - c)) ≤ 3 ^ (Nstar : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      calc
        _ ≤ M.gamma * ((Nstar : ℝ) * h) := mul_le_mul_of_nonneg_left hspanR hγ0.le
        _ = (Nstar : ℝ) * (M.gamma * h) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hγh' (Nat.cast_nonneg _)).trans_eq (mul_one _)
    have hsplit : M.gamma * (k : ℝ) = M.gamma * (c : ℝ) + M.gamma * ((k : ℝ) - c) := by ring
    rw [hsplit, Real.rpow_add three_pos, ← mul_assoc]
    have h₀ := (H₁ M hM.2.1 (hγ.trans (min_le_left _ _)) c c le_rfl).1
    change (sigmaBar M c)⁻¹ * (3 : ℝ) ^ (M.gamma * (c : ℝ)) ≤ _ at h₀
    refine (mul_le_mul h₀ hpow (Real.rpow_nonneg zero_le_three _) (by positivity)).trans ?_
    rw [mul_right_comm _ (Real.sqrt M.gamma)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  · constructor
    · have hratio := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans H)
      have h' : C₂ * M.gamma * (h : ℝ) ^ 2 ≤ C₂ := by
        rw [mul_assoc]
        exact mul_le_of_le_one_right (zero_le_one.trans hC₂) hγh
      exact (sub_le_iff_le_add.1 (hratio.trans h')).trans (by rw [add_comm]; exact le_max_left _ _)
    · rw [abs_sub_comm]
      exact ((le_add_of_nonneg_left (abs_nonneg _)).trans H).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂C hγ0.le) (sq_nonneg _))

end AnomalousScaling.TwoLevel
