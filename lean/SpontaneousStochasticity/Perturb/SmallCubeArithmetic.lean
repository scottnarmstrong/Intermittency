module

public import SpontaneousStochasticity.Perturb.ScaleArithmetic

/-! # Combining the normalized load and oscillation on a small cube -/

public section

namespace SpontaneousStochasticity.Perturb

/-- Scalar form of the small-cube estimate, before covering pairs in the parent
window. The two budgets are the volume comparison of the oscillation and the
normalized half-Hölder bound on the new load. -/
theorem perturb_small_cube_arithmetic {d m k β M Y gamma C D L G H Ψ t A Oq Fq : ℝ}
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (hM : β * M ≤ 1 / 4) (hγ : gamma ≤ 1 / 4)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hH : 0 ≤ H) (hΨ : 0 ≤ Ψ) (ht : 0 ≤ t)
    (hOq : Oq ≤ (3 : ℝ) ^ (d / 2 * (k + 2)) * ((3 : ℝ) ^ m * L))
    (hFq : Fq ≤ D * (3 : ℝ) ^ (gamma * k) * (3 : ℝ) ^ (m - k) *
      (3 : ℝ) ^ (-(1 - β) * k) * (G + H * Ψ))
    (hbound : (3 : ℝ) ^ ((1 - β) * (m - k)) * A ≤
      C * (3 : ℝ) ^ (β * (Y + M * k)) * (Oq + Fq) * t) :
    (3 : ℝ) ^ (-β * m) * A ≤ C * max ((3 : ℝ) ^ d) D * (3 : ℝ) ^ (β * Y) *
      ((3 : ℝ) ^ ((5 / 4 + d / 2) * k) * L + G + (3 : ℝ) ^ (-k / 2) * H * Ψ) * t := by
  let j := m - k
  let T := (3 : ℝ) ^ ((β * M - β) * k)
  let Z := (3 : ℝ) ^ (β * Y)
  let K := max ((3 : ℝ) ^ d) D
  have K₀ : 0 ≤ K := (Real.rpow_nonneg (by norm_num) d).trans (le_max_left _ _)
  have ho : (3 : ℝ) ^ (-j) * Oq ≤
      (3 : ℝ) ^ d * (3 : ℝ) ^ ((1 + d / 2) * k) * L := by
    refine (mul_le_mul_of_nonneg_left hOq (by positivity)).trans_eq ?_
    have he := perturb_oscillation_rescale d m k
    change (3 : ℝ) ^ (-j) * (3 : ℝ) ^ (d / 2 * (m + 2 - j)) =
      (3 : ℝ) ^ d * (3 : ℝ) ^ ((1 + d / 2) * k) * (3 : ℝ) ^ (-m) at he
    have hgap : m + 2 - j = k + 2 := by dsimp [j]; ring
    rw [hgap] at he
    have hprod : (3 : ℝ) ^ (-m) * (3 : ℝ) ^ m = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), neg_add_cancel, Real.rpow_zero]
    rw [← mul_assoc, ← mul_assoc, he, mul_assoc ((3 : ℝ) ^ d * _), hprod, mul_one]
  have ho' : T * ((3 : ℝ) ^ (-j) * Oq) ≤
      K * ((3 : ℝ) ^ ((5 / 4 + d / 2) * k) * L) := by
    refine (mul_le_mul_of_nonneg_left ho (by positivity)).trans ?_
    have hT := perturb_depth_oscillation_factor hβ hk hM
    calc
      _ ≤ (3 : ℝ) ^ (k / 4) * ((3 : ℝ) ^ d * (3 : ℝ) ^ ((1 + d / 2) * k) * L) :=
        mul_le_mul_of_nonneg_right hT (by positivity)
      _ = (3 : ℝ) ^ d * ((3 : ℝ) ^ ((5 / 4 + d / 2) * k) * L) := by
        have h := Real.rpow_add (by norm_num : (0 : ℝ) < 3) (k / 4) ((1 + d / 2) * k)
        rw [show k / 4 + (1 + d / 2) * k = (5 / 4 + d / 2) * k by ring] at h
        rw [h]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hf : (3 : ℝ) ^ (-j) * Fq ≤
      D * (3 : ℝ) ^ (gamma * k) * (3 : ℝ) ^ (-(1 - β) * k) * (G + H * Ψ) := by
    refine (mul_le_mul_of_nonneg_left hFq (by positivity)).trans_eq ?_
    have hprod : (3 : ℝ) ^ (-j) * (3 : ℝ) ^ j = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), neg_add_cancel, Real.rpow_zero]
    calc
      _ = (D * (3 : ℝ) ^ (gamma * k) * (3 : ℝ) ^ (-(1 - β) * k) * (G + H * Ψ)) *
          ((3 : ℝ) ^ (-j) * (3 : ℝ) ^ j) := by dsimp [j]; ring
      _ = _ := by rw [hprod, mul_one]
  have hf' : T * ((3 : ℝ) ^ (-j) * Fq) ≤
      K * (G + (3 : ℝ) ^ (-k / 2) * H * Ψ) := by
    refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
    have hT := perturb_depth_load_factor (β := β) hk hM hγ
    have hdecay : (3 : ℝ) ^ (-k / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hk])
    calc
      _ = D * (T * (3 : ℝ) ^ (gamma * k) * (3 : ℝ) ^ (-(1 - β) * k)) * (G + H * Ψ) := by ring
      _ ≤ D * (3 : ℝ) ^ (-k / 2) * (G + H * Ψ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hD) (by positivity)
      _ ≤ D * (G + (3 : ℝ) ^ (-k / 2) * H * Ψ) := by
        rw [mul_assoc, mul_add]
        have h' := mul_le_of_le_one_left hG hdecay
        rw [← mul_assoc ((3 : ℝ) ^ (-k / 2)) H Ψ]
        exact mul_le_mul_of_nonneg_left (add_le_add_left h' _) hD
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hscale : 0 < (3 : ℝ) ^ ((1 - β) * j) := by positivity
  calc
    _ = ((3 : ℝ) ^ (-β * m) / (3 : ℝ) ^ ((1 - β) * j)) *
        ((3 : ℝ) ^ ((1 - β) * j) * A) := by field_simp
    _ ≤ ((3 : ℝ) ^ (-β * m) / (3 : ℝ) ^ ((1 - β) * j)) *
        (C * (3 : ℝ) ^ (β * (Y + M * k)) * (Oq + Fq) * t) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (((3 : ℝ) ^ (-β * m) / (3 : ℝ) ^ ((1 - β) * j)) *
        (3 : ℝ) ^ (β * (Y + M * k))) * (C * (Oq + Fq) * t) := by ring
    _ = C * Z * (T * ((3 : ℝ) ^ (-j) * Oq) + T * ((3 : ℝ) ^ (-j) * Fq)) * t := by
      have h := perturb_depth_rescale m k β Y M
      change ((3 : ℝ) ^ (-β * m) / (3 : ℝ) ^ ((1 - β) * j)) * (3 : ℝ) ^ (β * (Y + M * k)) =
        Z * T * (3 : ℝ) ^ (-j) at h
      rw [h]
      ring
    _ ≤ C * Z * (K * ((3 : ℝ) ^ ((5 / 4 + d / 2) * k) * L) +
        K * (G + (3 : ℝ) ^ (-k / 2) * H * Ψ)) * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ho' hf') (by positivity)) ht
    _ = _ := by dsimp [K, Z]; ring

end SpontaneousStochasticity.Perturb
