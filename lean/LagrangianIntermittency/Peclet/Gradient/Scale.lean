module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The scale `t₀ = ½ (1 + θ)^{-1/α}` of Lemma 5.1 (`05-peclet.tex:18`)

`t₀ ≤ ½`, `θ t₀^α ≤ 1`, and `√((½)^d / t₀^d) = (1 + θ)^{d/(2α)}`.
-/

public section

namespace LagrangianIntermittency

/-- The scale `t₀ = ½ (1 + θ)^{-1/α}` at which the Campanato iteration of Lemma 5.1 starts. -/
noncomputable def ligradScale (α θ : ℝ) : ℝ := 1 / 2 * (1 + θ) ^ (-(1 / α))

variable {α θ : ℝ}

/-- `t₀ > 0`. -/
theorem ligradScale_pos (hθ : 0 ≤ θ) (α : ℝ) : 0 < ligradScale α θ := by
  unfold ligradScale
  have : 0 < 1 + θ := by linarith
  positivity

/-- `t₀ ≤ ½`, so that `B_{t₀}(x₀) ⊆ □_1` for `x₀ ∈ □_0`. -/
theorem ligradScale_le (hα : 0 < α) (hθ : 0 ≤ θ) : ligradScale α θ ≤ 1 / 2 := by
  unfold ligradScale
  have h : (1 + θ) ^ (-(1 / α)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by rw [neg_nonpos]; positivity)
  linarith

/-- `t₀^α = 2^{-α} (1 + θ)^{-1}`. -/
theorem ligradScale_rpow (hα : 0 < α) (hθ : 0 ≤ θ) :
    ligradScale α θ ^ α = (1 / 2) ^ α * (1 + θ)⁻¹ := by
  unfold ligradScale
  have h1 : 0 < 1 + θ := by linarith
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg h1.le _), ← Real.rpow_mul h1.le,
    show -(1 / α) * α = -1 by field_simp, Real.rpow_neg_one]

/-- `θ t₀^α ≤ 1`: the Hölder oscillation of `b` on `B_{t₀}` is at most one. -/
theorem ligradScale_mul_rpow_le (hα : 0 < α) (hθ : 0 ≤ θ) :
    θ * ligradScale α θ ^ α ≤ 1 := by
  rw [ligradScale_rpow hα hθ]
  have h1 : (1 / 2 : ℝ) ^ α ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hα.le
  have h2 : θ * (1 + θ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
  calc θ * ((1 / 2) ^ α * (1 + θ)⁻¹) = (1 / 2) ^ α * (θ * (1 + θ)⁻¹) := by ring
    _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- `√((½)^d / t₀^d) = (1 + θ)^{d/(2α)}`: the volume ratio `|B_{1/2}| / |B_{t₀}|` of 05:18. -/
theorem ligradScale_sqrt_ratio (hα : 0 < α) (hθ : 0 ≤ θ) (d : ℕ) :
    Real.sqrt ((1 / 2 : ℝ) ^ d / ligradScale α θ ^ d) = (1 + θ) ^ ((d : ℝ) / (2 * α)) := by
  have h1 : 0 < 1 + θ := by linarith
  have : (1 / 2 : ℝ) ^ d / ligradScale α θ ^ d = ((1 + θ) ^ (1 / α)) ^ d := by
    unfold ligradScale
    rw [← div_pow, Real.rpow_neg h1.le]
    field_simp
  rw [this, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg h1.le _),
    ← Real.rpow_mul h1.le]
  congr 1
  field_simp

end LagrangianIntermittency
