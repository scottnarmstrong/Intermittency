module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Smallness of `√γ |log γ|` as `γ ↓ 0` -/

public section

open Filter Topology

namespace IntermittentField

/-- For `γ` small, `1 ≤ |log γ|`, `K γ |log γ| ≤ 1` and `K √γ |log γ| ≤ 1/2`. -/
theorem ivpropB_small (K : ℝ) : ∃ g : ℝ, 0 < g ∧ ∀ γ : ℝ, 0 < γ → γ ≤ g →
    1 ≤ |Real.log γ| ∧ K * γ * |Real.log γ| ≤ 1 ∧ K * Real.sqrt γ * |Real.log γ| ≤ 1 / 2 := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) one_half_pos).abs
  rw [abs_zero] at h
  have hK : (0 : ℝ) < 1 / (2 * (|K| + 1)) := by positivity
  obtain ⟨g1, hg1, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h.eventually (gt_mem_nhds hK))
  refine ⟨min g1 (Real.exp (-1)), lt_min hg1 (Real.exp_pos _), fun γ hγ hle ↦ ?_⟩
  have hγ1 : γ ≤ Real.exp (-1) := hle.trans (min_le_right _ _)
  have hlog : Real.log γ ≤ -1 := (Real.log_le_iff_le_exp hγ).2 hγ1
  have hab : |Real.log γ| = -Real.log γ := abs_of_neg (by linarith only [hlog])
  have hγ' : γ ≤ 1 := hγ1.trans ((Real.exp_le_one_iff).2 (by norm_num))
  have hs : |Real.log γ * γ ^ (1 / 2 : ℝ)| < 1 / (2 * (|K| + 1)) :=
    hsub ⟨hγ, hle.trans (min_le_left _ _)⟩
  rw [← Real.sqrt_eq_rpow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), lt_div_iff₀ (by positivity)] at hs
  have hsq : γ ≤ Real.sqrt γ := by
    exact (Real.le_sqrt' hγ).2 (by nlinarith only [hγ, hγ'])
  have hf : 0 ≤ Real.sqrt γ * |Real.log γ| := by positivity
  have h2 : |K| * (Real.sqrt γ * |Real.log γ|) ≤ 1 / 2 := by
    nlinarith only [hs, abs_nonneg K, hf, mul_comm (|Real.log γ|) (Real.sqrt γ)]
  have h3 : K * Real.sqrt γ * |Real.log γ| ≤ |K| * (Real.sqrt γ * |Real.log γ|) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self K) hf
  refine ⟨by linarith only [hab, hlog], ?_, h3.trans h2⟩
  calc K * γ * |Real.log γ| ≤ |K| * (γ * |Real.log γ|) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) hγ.le)
          (abs_nonneg _)
    _ ≤ |K| * (Real.sqrt γ * |Real.log γ|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)) (abs_nonneg K)
    _ ≤ 1 := by linarith only [h2]

end IntermittentField
