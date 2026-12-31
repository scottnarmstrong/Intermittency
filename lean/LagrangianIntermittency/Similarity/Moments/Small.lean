module

public import AnomalousScaling.Frozen.Defs.blockLength
import LagrangianIntermittency.Cubes.Equipartition.Small
import IntermittentField.Exponents.Conventions.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Smallness thresholds for `γ` (Theorem 3.9, Step 0, `04-similarity.tex:18`)

The conditions on `γ_R`: `h = ⌈κ |log₃ γ|⌉` large and `γ h` small, `√γ |log γ|` small.
-/

public section

open AnomalousScaling

namespace LagrangianIntermittency

/-- For every `B` and `ε > 0`, `h ≥ B` and `γ h ≤ ε` for `γ` small. -/
theorem limomA_small_block {κ : ℝ} (hκ : 2 / 3 < κ) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      B ≤ (blockLength κ γ : ℝ) ∧ γ * (blockLength κ γ : ℝ) ≤ ε :=
  IntermittentField.exconv_blockLength_threshold hκ B hε

/-- `C √γ |log γ| + 3 γ log 3 ≤ 1` for `γ` small (the bounds of `abs_log_sigmaBar_div_sub_height_le`). -/
theorem limomA_small_chi (C : ℝ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      C * Real.sqrt γ * |Real.log γ| + 3 * γ * Real.log 3 ≤ 1 := by
  obtain ⟨γ₁, hγ₁, hexp, h⟩ := liequi_exists_small (δ := 1 / (|C| + 6)) (by positivity)
  refine ⟨γ₁, hγ₁, fun γ hγ hγc ↦ ?_⟩
  have ht := h γ hγ hγc
  have hlog : Real.log γ ≤ -1 := by
    have := Real.log_le_log hγ (hγc.trans hexp)
    rwa [Real.log_exp] at this
  have hlog1 : 1 ≤ |Real.log γ| := by rw [abs_of_neg (by linarith)]; linarith
  have hγ1 : γ ≤ 1 := (hγc.trans hexp).trans (Real.exp_le_one_iff.2 (by norm_num))
  have hs1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 hγ1
  have hγs : γ ≤ Real.sqrt γ * |Real.log γ| := by
    have : γ = Real.sqrt γ * Real.sqrt γ := (Real.mul_self_sqrt hγ.le).symm
    nlinarith [Real.sqrt_nonneg γ, mul_le_mul_of_nonneg_left hlog1 (Real.sqrt_nonneg γ)]
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hl30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have e1 : C * Real.sqrt γ * |Real.log γ| ≤ |C| * (Real.sqrt γ * |Real.log γ|) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have e2 : 3 * γ * Real.log 3 ≤ 6 * (Real.sqrt γ * |Real.log γ|) := by nlinarith
  rw [le_div_iff₀ (by positivity)] at ht
  nlinarith [abs_nonneg C]

/-- `C γ^{1/4} |log γ|^{1/2} ≤ 1/2` for `γ` small (Lemma 4.2 with `K = 2`, `ε = 1/2`). -/
theorem limomA_small_quarter {C : ℝ} (hC : 0 < C) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      C * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
  obtain ⟨γ₁, hγ₁, -, h⟩ := liequi_exists_small (δ := (1 / (2 * C)) ^ 2) (by positivity)
  refine ⟨γ₁, hγ₁, fun γ hγ hγc ↦ ?_⟩
  have e1 : Real.sqrt (Real.sqrt γ) = γ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hγ.le]; norm_num
  have h1 : γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ) = Real.sqrt (Real.sqrt γ * |Real.log γ|) := by
    rw [Real.sqrt_mul (Real.sqrt_nonneg _), e1, Real.sqrt_eq_rpow (|Real.log γ|)]
  have h2 : Real.sqrt (Real.sqrt γ * |Real.log γ|) ≤ 1 / (2 * C) := by
    refine (Real.sqrt_le_sqrt (h γ hγ hγc)).trans_eq ?_
    exact Real.sqrt_sq (by positivity)
  rw [mul_assoc, h1]
  rw [le_div_iff₀ (by positivity)] at h2
  nlinarith

end LagrangianIntermittency
