module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # `√γ |log γ| → 0` as `γ → 0⁺` -/

public section

namespace LagrangianIntermittency

/-- For every `δ > 0` there is `γ₁ ∈ (0, e⁻¹]` with `√γ |log γ| ≤ δ` for `0 < γ ≤ γ₁`. -/
theorem liequi_exists_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ Real.exp (-1) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → Real.sqrt γ * |Real.log γ| ≤ δ := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).abs
  rw [abs_zero] at h
  obtain ⟨ε, hε, hεs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1
    (h.eventually (Metric.closedBall_mem_nhds 0 hδ)))
  refine ⟨min (ε / 2) (Real.exp (-1)), lt_min (by linarith [hε.out]) (Real.exp_pos _),
    min_le_right _ _, fun γ hγ hγc ↦ ?_⟩
  have hmem : γ ∈ Set.Ioo 0 ε := ⟨hγ, by linarith [min_le_left (ε / 2) (Real.exp (-1)), hε.out]⟩
  have := hεs hmem
  simp only [Set.mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs,
    abs_abs] at this
  rwa [abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ.le _), ← Real.sqrt_eq_rpow, mul_comm] at this

end LagrangianIntermittency
