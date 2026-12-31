module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Collecting the factors of the conditional moment (Section 14.2, Steps 2d and 2e)

Source: `sections/14b-one.tex:305, 327-329`. The powers of the number `3^n` of cells, of `3^t = 3^{γ M H}`
and of `φ = 1 + √γ H̃_0`, for the near term and the far term, against the right side of (e.dif0.A) to the
power `5/4`. -/

public section

namespace ScalarMultifractal.One.Diff.Moments

/-- The near term and the far term together are at most
`(K 3^{-n/5} 3^t φ^{18} e^h)^{5/4}`. -/
theorem near_add_far_le {C₁ C₂ ρ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R n t φ h : ℝ, 0 ≤ R → 0 ≤ t → 1 ≤ φ → 0 ≤ h → R ≤ ρ * (3 : ℝ) ^ (-t) →
      R ^ (5 / 4 : ℝ) * (3 : ℝ) ^ (-(5 / 12 * n)) *
          (((3 : ℝ) ^ n * (C₁ * φ ^ 3) ^ (30 : ℝ)) ^ (1 / 6 : ℝ) *
            (C₂ * (3 : ℝ) ^ (3 * t) * φ ^ 9 * Real.exp h) ^ (5 / 6 : ℝ)) +
        (3 : ℝ) ^ (-(5 / 4 * n)) * ((3 : ℝ) ^ n * (C₁ * φ ^ 3) ^ (15 / 2 : ℝ)) ≤
      (K * (3 : ℝ) ^ (-(n / 5)) * (3 : ℝ) ^ t * φ ^ 18 * Real.exp h) ^ (5 / 4 : ℝ) := by
  set k₁ := Real.log C₁
  set k₂ := Real.log C₂
  set r := Real.log ρ
  set A := 5 / 4 * r + 5 * k₁ + 5 / 6 * k₂
  set B := 15 / 2 * k₁
  refine ⟨(Real.exp A + Real.exp B) ^ (4 / 5 : ℝ), by positivity, fun R n t φ h hR ht hφ hh hRρ ↦ ?_⟩
  have hφ0 : 0 < φ := by linarith
  set f := Real.log φ
  have hf : 0 ≤ f := Real.log_nonneg hφ
  set l := Real.log 3
  have hl : 0 < l := Real.log_pos (by norm_num)
  have e3 (x : ℝ) : (3 : ℝ) ^ x = Real.exp (l * x) := Real.rpow_def_of_pos (by norm_num) x
  have hK : ((Real.exp A + Real.exp B) ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) = Real.exp A + Real.exp B := by
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hlt : 0 ≤ l * t := by positivity
  have hrhs : ((Real.exp A + Real.exp B) ^ (4 / 5 : ℝ) * (3 : ℝ) ^ (-(n / 5)) * (3 : ℝ) ^ t * φ ^ 18 *
      Real.exp h) ^ (5 / 4 : ℝ) = (Real.exp A + Real.exp B) *
        Real.exp (l * (-(n / 4)) + l * (5 / 4 * t) + 45 / 2 * f + 5 / 4 * h) := by
    rw [show (Real.exp A + Real.exp B) ^ (4 / 5 : ℝ) * (3 : ℝ) ^ (-(n / 5)) * (3 : ℝ) ^ t * φ ^ 18 *
        Real.exp h = (Real.exp A + Real.exp B) ^ (4 / 5 : ℝ) *
          ((3 : ℝ) ^ (-(n / 5)) * (3 : ℝ) ^ t * φ ^ 18 * Real.exp h) by ring,
      Real.mul_rpow (by positivity) (by positivity), hK, e3, e3, ← Real.exp_log hφ0]
    simp only [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_mul]
    congr 2
    push_cast
    ring
  have hnear : R ^ (5 / 4 : ℝ) * (3 : ℝ) ^ (-(5 / 12 * n)) *
      (((3 : ℝ) ^ n * (C₁ * φ ^ 3) ^ (30 : ℝ)) ^ (1 / 6 : ℝ) *
        (C₂ * (3 : ℝ) ^ (3 * t) * φ ^ 9 * Real.exp h) ^ (5 / 6 : ℝ)) ≤
      Real.exp A * Real.exp (l * (-(n / 4)) + l * (5 / 4 * t) + 45 / 2 * f + 5 / 4 * h) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hR hRρ (by norm_num)) (by positivity)) (by positivity)).trans ?_
    simp only [e3]
    rw [← Real.exp_log hφ0, ← Real.exp_log hC₁, ← Real.exp_log hC₂, ← Real.exp_log hρ]
    simp only [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    simp only [A]
    linarith
  have hfar : (3 : ℝ) ^ (-(5 / 4 * n)) * ((3 : ℝ) ^ n * (C₁ * φ ^ 3) ^ (15 / 2 : ℝ)) ≤
      Real.exp B * Real.exp (l * (-(n / 4)) + l * (5 / 4 * t) + 45 / 2 * f + 5 / 4 * h) := by
    simp only [e3]
    rw [← Real.exp_log hφ0, ← Real.exp_log hC₁]
    simp only [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    simp only [B]
    linarith
  rw [hrhs, add_mul]
  exact add_le_add hnear hfar

end ScalarMultifractal.One.Diff.Moments
