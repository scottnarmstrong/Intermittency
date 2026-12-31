module

public import SpontaneousStochasticity.LocalBlock.CellNeighbors
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The volume-weighted count of the fine pairing tests -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open scoped ENNReal

/-- At the origin, the meeting fine centers fit in the integer box with
half-width 3^(k+1), uniformly in the bottom scale m. -/
theorem localBlock_card_fineNeighbors {d : ℕ} (m k : ℤ) (hk : 0 ≤ k) :
    ((localBlock_fineNeighbors m k (0 : Vec d)).card : ℝ) ≤
      (7 * (3 : ℝ) ^ k) ^ d := by
  let a := (3 : ℝ) ^ m
  let b := (3 : ℝ) ^ (m - 1)
  let R := (3 : ℝ) ^ (m + k)
  let N := (3 : ℕ) ^ k.toNat * 3
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hN : (N : ℝ) = 3 * (3 : ℝ) ^ k := by
    dsimp only [N]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg hk]
    ring
  have hR' : R = a * (3 : ℝ) ^ k := zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0) _ _
  have hb' : a = 3 * b := by
    dsimp only [a, b]
    have h := zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0) 1 (m - 1)
    rw [zpow_one, show 1 + (m - 1) = m by omega] at h
    exact h
  have hka : 1 ≤ (3 : ℝ) ^ k := one_le_zpow₀ (by norm_num) hk
  have hS : localBlock_fineNeighbors m k (0 : Vec d) ⊆ localBlock_parentGrid d N := by
    intro l hl
    obtain ⟨x, hx, hx₀⟩ := (localBlock_mem_fineNeighbors m k (0 : Vec d) l).mp hl
    rw [localBlock_parentGrid, Finset.mem_Icc]
    have hh (i : Fin d) : |(l i : ℝ)| ≤ (N : ℝ) := by
      have hxi := Set.mem_pi.1 hx i (Set.mem_univ _)
      have hzi := Set.mem_pi.1 hx₀ i (Set.mem_univ _)
      change b * (l i : ℝ) - a / 2 < x i ∧ x i < b * (l i : ℝ) + a / 2 at hxi
      change 0 - R / 2 < x i ∧ x i < 0 + R / 2 at hzi
      have hN' : b * (N : ℝ) = R := by rw [hN, hR', hb']; ring
      have haR : a ≤ R := by
        rw [hR']
        exact le_mul_of_one_le_right ha.le hka
      rw [abs_le]
      constructor
      · apply le_of_mul_le_mul_left _ hb
        rw [mul_neg, hN']
        linarith only [hxi.2, hzi.1, haR]
      · apply le_of_mul_le_mul_left _ hb
        rw [hN']
        linarith only [hxi.1, hzi.2, haR]
    exact ⟨fun i => by exact_mod_cast (abs_le.mp (hh i)).1,
      fun i => by exact_mod_cast (abs_le.mp (hh i)).2⟩
  have hc := Finset.card_le_card hS
  rw [localBlock_card_parentGrid] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  rw [hN]
  linarith only [hka]

/-- The factor retained by the finite localization is at most 7^d after
turning the sum of fine scores into its arithmetic average. -/
theorem localBlock_volume_card_fineNeighbors {d : ℕ} (m k : ℤ) (hk : 0 ≤ k) :
    ((volume (openCube (0 : Vec d) ((3 : ℝ) ^ m))).toReal /
      (volume (openCube (0 : Vec d) ((3 : ℝ) ^ (m + k)))).toReal) *
      (localBlock_fineNeighbors m k (0 : Vec d)).card ≤ (7 : ℝ) ^ d := by
  let a := (3 : ℝ) ^ m
  let b := (3 : ℝ) ^ k
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  change ((volume (openCube (0 : Vec d) a)).toReal /
      (volume (openCube (0 : Vec d) (a * b))).toReal) * _ ≤ _
  rw [Classical.volume_openCube_side _ ha, Classical.volume_openCube_side _ (mul_pos ha hb),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), mul_pow]
  have h₀ : a ^ d / (a ^ d * b ^ d) = (b ^ d)⁻¹ := by field_simp
  rw [h₀]
  refine (mul_le_mul_of_nonneg_left (localBlock_card_fineNeighbors m k hk)
    (inv_nonneg.mpr (pow_nonneg hb.le _))).trans_eq ?_
  change (b ^ d)⁻¹ * (7 * b) ^ d = _
  rw [mul_pow, mul_comm ((7 : ℝ) ^ d), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hb.ne'), one_mul]

end SpontaneousStochasticity.LocalBlock
