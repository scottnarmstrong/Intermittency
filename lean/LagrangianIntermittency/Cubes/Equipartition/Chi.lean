module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
import IntermittentField.Frozen.abs_log_sigmaBar_div_sub_height_le
import IntermittentField.Frozen.exp_two_mul_height_and_bounds
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.Cubes.Oscillation.Height

/-! # The ratio `χ = σ̄_{m-K}/σ̄_m` (`03-cubes.tex:34`)

By the second and third relations of `(e.height.id)` with `n = m - K`:
`|log χ| ≤ H_m(m-K) + C √γ |log γ| + 2 γ log 3 ≤ ρ_K := C √γ |log γ| + K γ log 3`. -/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

theorem liequi_abs_log_chi_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (K : ℕ) (m : ℤ), 2 ≤ K →
      |Real.log (sigmaBar M (m - K) / sigmaBar M m)| ≤
        C * Real.sqrt γ * |Real.log γ| + K * γ * Real.log 3 := by
  obtain ⟨γ₀, C, hγ₀, h⟩ := abs_log_sigmaBar_div_sub_height_le d hd cstar hcstar
  refine ⟨C, min γ₀ (1 / 4), lt_min hγ₀ (by norm_num), min_le_right _ _,
    fun γ hγ hγc M hM hRot K m hK ↦ ?_⟩
  have hn : (m - K : ℤ) + 2 ≤ m := by omega
  have h1 := h γ hγ (hγc.trans (min_le_left _ _)) M hM hRot (m - K) m hn
  obtain ⟨-, -, h3⟩ := exp_two_mul_height_and_bounds cstar hcstar γ ⟨hγ, hγc.trans (min_le_right _ _)⟩
    M.nu M.nu_pos.le (m - K) m (by omega)
  have h4 := gnsplit_height_nonneg (ν := M.nu) hγ hcstar.1 (m := m) (l := m - K) (by omega)
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have ht : γ * ((m : ℝ) - ((m - K : ℤ) : ℝ) - 2) * Real.log 3 = (K - 2) * γ * Real.log 3 := by
    push_cast; ring
  simp only [ht] at h3
  have e : Real.log (sigmaBar M (m - K) / sigmaBar M m) =
      -Real.log (sigmaBar M m / sigmaBar M (m - K)) := by rw [← Real.log_inv, inv_div]
  have h5 := abs_sub_abs_le_abs_sub (Real.log (sigmaBar M m / sigmaBar M (m - K)))
    (height M.nu γ cstar m (m - K))
  rw [e, abs_neg, abs_of_nonneg h4] at *
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  nlinarith [h5, h1, h3, hlog3]

end LagrangianIntermittency
