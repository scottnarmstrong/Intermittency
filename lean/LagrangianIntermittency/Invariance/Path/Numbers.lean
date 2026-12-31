module

public import LagrangianIntermittency.Invariance.Parameters.Defs

/-! # The numbers of Proposition `p.clt`, Step 6

`sections/10-clt.tex:106`: the displacement `3^{n₂−n} ≤ 3 N^{-1/4}` and the time condition
`τ_{n₂}/(δ τ_n) ≥ N^{1/2}/(2 s₊) ≥ 3 C_ex` of the exit estimate at the scale `n₂`. -/

public section

namespace LagrangianIntermittency.Invariance

/-- `3^{-(n−n₂)} ≤ 3 N^{-1/4}`. -/
theorem llclt3_inv_three_pow_dn2_le (γ : ℝ) (K : ℤ) (hN : 0 < ltpar_N γ K) :
    ((3 : ℝ) ^ ltpar_dn2 γ K)⁻¹ ≤ 3 * (ltpar_N γ K : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hN0 : (0 : ℝ) < ltpar_N γ K := by exact_mod_cast hN
  have h3 : (ltpar_N γ K : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * 3 ^ ltpar_dn2 γ K := by
    have hlt : Real.logb 3 (ltpar_N γ K) / 4 < (ltpar_dn2 γ K : ℝ) + 1 := by
      rw [ltpar_dn2]; exact Nat.lt_floor_add_one _
    have e : (ltpar_N γ K : ℝ) ^ (1 / 4 : ℝ) = (3 : ℝ) ^ (Real.logb 3 (ltpar_N γ K) / 4) := by
      conv_lhs => rw [← Real.rpow_logb (b := 3) (by norm_num) (by norm_num) hN0]
      rw [← Real.rpow_mul (by norm_num), mul_one_div]
    rw [e, ← pow_succ', ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
  rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hN0 _), one_mul]
  exact h3

/-- The time condition of the exit estimate at the scale `n₂`, with `t = δ τ_n`, `δ = s₊/N`, and
`T = τ_{n₂} ≥ ½ N^{-1/2} τ_n`. -/
theorem llclt3_time {Cex cex sp τ T Ξ N : ℝ} (hCex : 1 ≤ Cex) (hcex : 0 ≤ cex) (hsp : 0 < sp)
    (hτ : 0 < τ) (hN : (6 * Cex * sp) ^ 2 ≤ N) (hΞ : Ξ ≤ 3)
    (hT : 1 / 2 * (Real.sqrt N)⁻¹ * τ ≤ T) :
    0 < sp / N * τ ∧ sp / N * τ ≤ T ∧ Cex * Ξ * (sp / N * τ) ≤ T ∧
      Real.exp (-(cex * (T / (sp / N * τ)))) ≤
        Real.exp (-(cex * Real.sqrt N / (2 * sp))) := by
  have hN0 : 0 < N := lt_of_lt_of_le
    (pow_pos (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hCex)) hsp) 2) hN
  set r : ℝ := Real.sqrt N with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hN0
  have hr2 : N = r ^ 2 := (Real.sq_sqrt hN0.le).symm
  have hr6 : 6 * Cex * sp ≤ r := Real.le_sqrt_of_sq_le hN
  set s : ℝ := r / (2 * sp) with hs
  have hs3 : 3 * Cex ≤ s := by
    rw [hs, le_div_iff₀ (mul_pos two_pos hsp)]; linarith
  have hs1 : 1 ≤ s := by linarith
  set t : ℝ := sp / N * τ with ht
  have ht0 : 0 < t := mul_pos (div_pos hsp hN0) hτ
  have hst : s * t ≤ T := by
    refine le_of_eq_of_le ?_ hT
    rw [hs, ht, hr2]
    field_simp
  refine ⟨ht0, (le_mul_of_one_le_left ht0.le hs1).trans hst, ?_, ?_⟩
  · have h1 : Cex * Ξ ≤ 3 * Cex :=
      (mul_le_mul_of_nonneg_left hΞ (zero_le_one.trans hCex)).trans_eq (mul_comm _ _)
    exact (mul_le_mul_of_nonneg_right (h1.trans hs3) ht0.le).trans hst
  · refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcex
    rwa [le_div_iff₀ ht0]

end LagrangianIntermittency.Invariance
