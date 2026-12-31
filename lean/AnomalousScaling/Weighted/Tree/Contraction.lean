module

public import AnomalousScaling.Weighted.Weights.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The scalar contraction in the tree estimate

The three shell-weight regimes of `sections/08-weighted.tex:620–628`.
-/

public section

namespace AnomalousScaling.Weighted

/-- The recursion contracts when the small-shell bound `B` fits the small and
middle budgets and the large-shell weight uses coefficient `K`. -/
theorem tree_coefficient_le_of_budgets {csg θ₀ θ₁ qh Csl Cχ Ch Γ₀ p x K B : ℝ}
    (hcsg : 0 ≤ csg) (hθ₁ : 0 < θ₁) (hq : 0 < qh) (hq₄ : qh ≤ 1 / 4)
    (hθ₀ : θ₀ = θ₁ / (2 * qh)) (hp : 1 ≤ p) (hsl : 0 ≤ Csl) (hχ : 0 ≤ Cχ)
    (hCh : 0 ≤ Ch) (hΓ₀ : Γ₀ ≤ 1 / 4)
    (hK : 1 ≤ K) (hKB : 2 * B ≤ 4 * K) (hB : (9 : ℝ) ^ (1 / p) ≤ B)
    (hsmall : 1 / 8 + B * Γ₀ ≤ 1)
    (hLarge : 4 * (4 * (1 + Csl * Cχ + K * Ch)) ^ (3 * p) ≤
      Real.exp ((csg / 128) * θ₁ ^ 2 / 2)) :
    let CΦ := 4 * (1 + Csl * Cχ + K * Ch)
    let Γ := Γ₀ + (if θ₀ < x then 2 * Csl * Cχ else 0) + (if θ₁ < x then 2 * Ch else 0)
    1 / 8 + (Real.sqrt 8 * phiBarWeight csg θ₀ θ₁ CΦ p x) ^ (1 / p) * Γ ≤
      phiWeight csg θ₁ CΦ p x ^ (1 / p) := by
  intro CΦ Γ
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < 1 / p := one_div_pos.mpr hp0
  have hq1 : 1 / p ≤ 1 := by simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hp
  have hKCh := mul_le_mul_of_nonneg_right hK hCh
  have hC4 : 4 ≤ CΦ := by
    dsimp only [CΦ]
    nlinarith only [mul_nonneg hsl hχ, hKCh, hCh]
  have hC1 : 1 ≤ CΦ := by linarith only [hC4]
  have hC0 : 0 < CΦ := zero_lt_one.trans_le hC1
  have hθ : θ₁ ≤ θ₀ := by
    rw [hθ₀, le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right hθ₁.le (by linarith only [hq₄])
  have hψ : 1 ≤ psiWeight csg θ₁ x := by
    unfold psiWeight
    exact Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (le_max_right _ _))
  have hΦ : psiWeight csg θ₁ x ≤ phiWeight csg θ₁ CΦ p x := by
    unfold phiWeight
    split_ifs
    · exact le_add_of_nonneg_right (Real.rpow_nonneg hC0.le _)
    · rw [add_zero]
  have hroot : 1 ≤ phiWeight csg θ₁ CΦ p x ^ (1 / p) :=
    Real.one_le_rpow (hψ.trans hΦ) hq0.le
  have hsqrt : Real.sqrt (8 : ℝ) ≤ 3 := (Real.sqrt_le_iff).2 (by norm_num)
  have hsqrtRoot : Real.sqrt (8 : ℝ) ^ (1 / p) ≤ 3 := by
    calc
      _ ≤ (3 : ℝ) ^ (1 / p) := Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt hq0.le
      _ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
      _ = 3 := Real.rpow_one _
  by_cases hhigh : θ₀ < x
  · have hΓ : Γ ≤ CΦ / 2 := by
      dsimp only [Γ, CΦ]
      rw [ite_eq_left hhigh, ite_eq_left (hθ.trans_lt hhigh)]
      linarith only [hΓ₀, hKCh]
    have hbar := phiBarWeight_le hcsg hθ₁ hC1 hq hq₄ hθ₀ hLarge hhigh
    have hA : (Real.sqrt 8 * phiBarWeight csg θ₀ θ₁ CΦ p x) ^ (1 / p) ≤
        3 * CΦ⁻¹ ^ (2 : ℕ) * phiWeight csg θ₁ CΦ p x ^ (1 / p) := by
      have hbar0 : 0 ≤ phiBarWeight csg θ₀ θ₁ CΦ p x := by
        rw [phiBarWeight, ite_eq_right (not_le.mpr hhigh)]
        positivity
      have h := Real.rpow_le_rpow (mul_nonneg (Real.sqrt_nonneg 8) hbar0)
        (mul_le_mul_of_nonneg_left hbar (Real.sqrt_nonneg 8)) hq0.le
      rw [Real.mul_rpow (Real.sqrt_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hC0.le _) (zero_le_one.trans hψ)),
        Real.mul_rpow (Real.rpow_nonneg hC0.le _) (zero_le_one.trans hψ),
        ← Real.rpow_mul hC0.le, show (-2 * p) * (1 / p) = -2 by field_simp,
        Real.rpow_neg hC0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← inv_pow, ← mul_assoc] at h
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hsqrtRoot (sq_nonneg _))
        (Real.rpow_le_rpow (zero_le_one.trans hψ) hΦ hq0.le) (Real.rpow_nonneg (zero_le_one.trans hψ) _)
        (by positivity))
    have hA0 : 0 ≤ (Real.sqrt 8 * phiBarWeight csg θ₀ θ₁ CΦ p x) ^ (1 / p) := by
      rw [phiBarWeight, ite_eq_right (not_le.mpr hhigh)]
      positivity
    have hh := (mul_le_mul_of_nonneg_left hΓ hA0).trans
      (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ CΦ / 2))
    have hh' : (Real.sqrt 8 * phiBarWeight csg θ₀ θ₁ CΦ p x) ^ (1 / p) * Γ ≤
        3 / 8 * phiWeight csg θ₁ CΦ p x ^ (1 / p) := by
      refine hh.trans ?_
      calc
        _ = 3 / 2 * CΦ⁻¹ * phiWeight csg θ₁ CΦ p x ^ (1 / p) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by
            have H := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hC4
            rw [one_div, one_div] at H
            linarith only [H])
          (Real.rpow_nonneg ((zero_le_one.trans hψ).trans hΦ) _)
    linarith only [hh', hroot]
  have hA : (Real.sqrt 8 * phiBarWeight csg θ₀ θ₁ CΦ p x) ^ (1 / p) ≤ B := by
    rw [phiBarWeight, ite_eq_left (not_lt.mp hhigh)]
    calc
      _ ≤ (9 : ℝ) ^ (1 / p) := Real.rpow_le_rpow (by positivity) (by linarith only [hsqrt]) hq0.le
      _ ≤ B := hB
  have hA0 : 0 ≤ (Real.sqrt 8 * phiBarWeight csg θ₀ θ₁ CΦ p x) ^ (1 / p) := by
    rw [phiBarWeight, ite_eq_left (not_lt.mp hhigh)]
    positivity
  by_cases hmid : θ₁ < x
  · have hΓ : Γ = Γ₀ + 2 * Ch := by
      simp only [Γ, ite_eq_right hhigh, ite_eq_left hmid, add_zero]
    have hΦC : CΦ ^ p ≤ phiWeight csg θ₁ CΦ p x := by
      rw [phiWeight, ite_eq_left hmid]
      exact le_add_of_nonneg_left (zero_le_one.trans hψ)
    have hrootC := Real.rpow_le_rpow (Real.rpow_nonneg hC0.le _) hΦC hq0.le
    rw [← Real.rpow_mul hC0.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hrootC
    rcases le_total Γ 0 with hneg | hpos
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hA0 hneg, hroot]
    rw [hΓ] at hpos ⊢
    refine (add_le_add_right (mul_le_mul_of_nonneg_right hA hpos) _).trans (le_trans ?_ hrootC)
    dsimp only [CΦ]
    nlinarith only [hsmall, mul_nonneg hsl hχ, mul_le_mul_of_nonneg_right hKB hCh]
  · have hΓ : Γ = Γ₀ := by simp only [Γ, ite_eq_right hhigh, ite_eq_right hmid, add_zero]
    rw [hΓ]
    rcases le_total Γ₀ 0 with hneg | hpos
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hA0 hneg, hroot]
    linarith only [mul_le_mul_of_nonneg_right hA hpos, hsmall, hroot]

/-- The factor left by one recursion step fits under the parent weight. -/
theorem tree_recursion_coefficient_le {csg θ₀ θ₁ qh Csl Cχ Ch Γ₀ p x : ℝ}
    (hcsg : 0 ≤ csg) (hθ₁ : 0 < θ₁) (hq : 0 < qh) (hq₄ : qh ≤ 1 / 4)
    (hθ₀ : θ₀ = θ₁ / (2 * qh)) (hp : 2 ≤ p) (hsl : 0 ≤ Csl) (hχ : 0 ≤ Cχ)
    (hCh : 0 ≤ Ch) (hΓ₀ : Γ₀ ≤ 1 / 4)
    (hLarge : 4 * (phiCoefficient Csl Cχ Ch) ^ (3 * p) ≤
      Real.exp ((csg / 128) * θ₁ ^ 2 / 2)) :
    let CΦ := phiCoefficient Csl Cχ Ch
    let Γ := Γ₀ + (if θ₀ < x then 2 * Csl * Cχ else 0) + (if θ₁ < x then 2 * Ch else 0)
    1 / 8 + (Real.sqrt 8 * phiBarWeight csg θ₀ θ₁ CΦ p x) ^ (1 / p) * Γ ≤
      phiWeight csg θ₁ CΦ p x ^ (1 / p) := by
  refine tree_coefficient_le_of_budgets (K := 2) (B := 3) hcsg hθ₁ hq hq₄ hθ₀
    (by linarith only [hp]) hsl hχ hCh hΓ₀ (by norm_num) (by norm_num) ?_
    (by linarith only [hΓ₀]) hLarge
  calc
    _ ≤ (9 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_div_le_one_div_of_le zero_lt_two hp)
    _ = 3 := by rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)

end AnomalousScaling.Weighted
