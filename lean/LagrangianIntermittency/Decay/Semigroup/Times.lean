module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import LagrangianIntermittency.Invariance.Parameters.Ratio

/-!
# The diffusivities and the diffusive times of two scales (`e.decay.times`)

`sections/12-decay.tex:11-14`: for small `γ` and `l' ≤ l`, the comparisons of `σ̄_l` and `σ̄_{l'}` and the
bound on `σ̄_l^{−1} 3^{γ l}` (AZ Lemma 5.2(a), (5.2), as `effectiveDiffusivity_comparisons`), and the
resulting comparisons of `τ_l = 3^{2l}/σ̄_l` and `τ_{l'}`.
-/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling

namespace LagrangianIntermittency.Decay

/-- **`e.decay.times`** (12:11-14): for `γ ≤ γ₀(d, c*)` and all integers `l' ≤ l`, the three
comparisons of `σ̄`, `τ` and `σ̄_l^{−1} 3^{γ l}`. -/
theorem lldec1a_times (d : ℕ) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ → ∀ l' l : ℤ, l' ≤ l →
      (1 / 2 * sigmaBar M l' ≤ sigmaBar M l ∧
        sigmaBar M l ≤ 2 * (3 : ℝ) ^ (γ * ((l : ℝ) - l')) * sigmaBar M l') ∧
      (1 / 2 * (3 : ℝ) ^ ((7 : ℝ) * ((l : ℝ) - l') / 4) ≤
          diffusiveTime M l / diffusiveTime M l' ∧
        diffusiveTime M l / diffusiveTime M l' ≤ 2 * (9 : ℝ) ^ (l - l')) ∧
      (sigmaBar M l)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤ C * Real.sqrt γ := by
  obtain ⟨_, -, h⟩ := AnomalousScaling.Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₀, hγ₀, h⟩ := h cstar hc
  refine ⟨3 / 2 * cstar ^ (-(1 / 2 : ℝ)), γ₀, by positivity, hγ₀.1, hγ₀.2,
    fun γ M hM hγ l' l hl ↦ ?_⟩
  have h5 := (h γ M hM).2 hγ
  have hσ (k : ℤ) : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hτ (k : ℤ) : 0 < diffusiveTime M k := div_pos (zpow_pos (by norm_num) _) (hσ k)
  have hs : 1 / 2 * sigmaBar M l' ≤ sigmaBar M l ∧
      sigmaBar M l ≤ 2 * (3 : ℝ) ^ (γ * ((l : ℝ) - l')) * sigmaBar M l' :=
    ⟨(h5 l' l hl).1, (h5 l' l hl).2.1⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, l = l' + j := ⟨(l - l').toNat, by omega⟩
  refine ⟨hs, ⟨?_, ?_⟩, (h5 l l le_rfl).2.2⟩
  · have h := Invariance.ltpar_tau_up (σ := sigmaBar M) (τ := diffusiveTime M) (γ := γ) hσ
      (fun _ ↦ rfl) (fun a b hab ↦ (h5 a b hab).2.1) (hγ.trans hγ₀.2) l' j
    have e : (l : ℝ) - l' = j := by
      rw [hj]
      push_cast
      ring
    rwa [le_div_iff₀ (hτ l'), e, hj]
  · have h := Invariance.ltpar_tau_down (σ := sigmaBar M) (τ := diffusiveTime M) (X := 9 ^ j) hσ
      (fun _ ↦ rfl) (fun a b hab ↦ (h5 a b hab).1) l le_rfl
    have e : l - (j : ℤ) = l' := by omega
    have e' : l - l' = (j : ℤ) := by omega
    have h9 : (0 : ℝ) < 9 ^ j := by positivity
    rw [e] at h
    rw [div_le_iff₀ (hτ l'), e', zpow_natCast]
    calc diffusiveTime M l = 2 * 9 ^ j * (1 / 2 * (9 ^ j)⁻¹ * diffusiveTime M l) := by field_simp
      _ ≤ 2 * 9 ^ j * diffusiveTime M l' := mul_le_mul_of_nonneg_left h (by positivity)

end LagrangianIntermittency.Decay
