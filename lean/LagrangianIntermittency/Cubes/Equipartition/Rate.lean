module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LagrangianIntermittency.Cubes.Equipartition.Small

/-! # The rates in `η = A √γ |log γ|` (`03-cubes.tex:46-47`)

`C (η^{1/2} + η + η²) → 0` as `γ → 0⁺`, and for small `γ` it is at most `3 C √A γ^{1/4} |log γ|^{1/2}`. -/

public section

namespace LagrangianIntermittency

/-- `η^{1/2} + η + η² ≤ 3 η^{1/2}` for `0 ≤ η ≤ 1`. -/
theorem liequi_poly_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    Real.sqrt η + η + η ^ 2 ≤ 3 * Real.sqrt η := by
  have hs := Real.sq_sqrt h0
  have hs0 := Real.sqrt_nonneg η
  have hs1 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr h1
  nlinarith [mul_nonneg hs0 hs0, mul_nonneg (mul_nonneg hs0 hs0) hs0]

theorem liequi_rate_one {A C ε : ℝ} (hA : 0 < A) (hC : 0 < C) (hε : 0 < ε) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      C * (Real.sqrt (A * Real.sqrt γ * |Real.log γ|) + A * Real.sqrt γ * |Real.log γ| +
        (A * Real.sqrt γ * |Real.log γ|) ^ 2) ≤ ε := by
  obtain ⟨γ₁, hγ₁, -, h⟩ := liequi_exists_small (δ := min 1 ((ε / (3 * C)) ^ 2) / A)
    (by positivity)
  refine ⟨γ₁, hγ₁, fun γ hγ hγc ↦ ?_⟩
  have hs := h γ hγ hγc
  have hη : A * Real.sqrt γ * |Real.log γ| ≤ min 1 ((ε / (3 * C)) ^ 2) := by
    rw [mul_assoc]; rwa [le_div_iff₀ hA, mul_comm] at hs
  have hη0 : 0 ≤ A * Real.sqrt γ * |Real.log γ| := by positivity
  refine (mul_le_mul_of_nonneg_left (liequi_poly_le hη0 (hη.trans (min_le_left _ _))) hC.le).trans ?_
  have : Real.sqrt (A * Real.sqrt γ * |Real.log γ|) ≤ ε / (3 * C) := by
    refine (Real.sqrt_le_sqrt (hη.trans (min_le_right _ _))).trans_eq ?_
    exact Real.sqrt_sq (by positivity)
  rw [le_div_iff₀ (by positivity)] at this
  nlinarith

theorem liequi_rate_two {A C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ c →
      C * (Real.sqrt (A * Real.sqrt γ * |Real.log γ|) + A * Real.sqrt γ * |Real.log γ| +
        (A * Real.sqrt γ * |Real.log γ|) ^ 2) ≤
      3 * C * Real.sqrt A * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ) := by
  obtain ⟨c, hc, -, h⟩ := liequi_exists_small (δ := 1 / A) (by positivity)
  refine ⟨c, hc, fun γ hγ hγc ↦ ?_⟩
  have hs := h γ hγ hγc
  have hη : A * Real.sqrt γ * |Real.log γ| ≤ 1 := by
    rw [mul_assoc]; rwa [le_div_iff₀ hA, mul_comm] at hs
  have hη0 : 0 ≤ A * Real.sqrt γ * |Real.log γ| := by positivity
  refine (mul_le_mul_of_nonneg_left (liequi_poly_le hη0 hη) hC.le).trans_eq ?_
  have e1 : Real.sqrt (Real.sqrt γ) = γ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hγ.le]; norm_num
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hA.le, e1, Real.sqrt_eq_rpow (|Real.log γ|)]
  ring

end LagrangianIntermittency
