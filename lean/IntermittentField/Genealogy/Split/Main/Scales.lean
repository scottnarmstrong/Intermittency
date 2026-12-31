module

public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.pairScale
public import IntermittentField.Genealogy.Split.Density
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Frozen.height_eq_log_profile_div
import IntermittentField.Heights.Profile

/-! # Elementary facts on the scales of the configuration (`06:40`, `06:66`, `06:76`)

The pair scale of a point with itself and its symmetry, the sign of the heights, the bound `|r_i| ≤ 3^{l_+}`, and the
marginal-constant inequality `(3^{l_+ + h})^d ≤ 2 (2 · core)^d` once `ε_♯ ≤ 1/2`. -/

public section

open Homogenization Filter Topology AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

/-- `l_ii = n_i`. -/
theorem gnsplit_pairScale_self (m : ℤ) (x : Vec d) {n : ℤ} (hn : n ≤ m - 2) : pairScale m x x n n = n := by
  have h := gndesc_le_pairScale m x x hn hn
  rw [max_self] at h
  refine le_antisymm ((min_le_right _ _).trans (by
    rw [sub_self, norm_zero, max_eq_left (by positivity), max_self, ← Real.rpow_intCast,
      Real.logb_rpow (by norm_num) (by norm_num), Int.ceil_intCast])) h

/-- The pair scale is symmetric. -/
theorem gnsplit_pairScale_comm (m : ℤ) (x y : Vec d) (ni nj : ℤ) :
    pairScale m x y ni nj = pairScale m y x nj ni := by
  simp only [pairScale, norm_sub_rev x y, max_comm ((3 : ℝ) ^ ni)]

/-- The heights are nonnegative. -/
theorem gnsplit_height_nonneg {ν γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) {m l : ℤ} (hl : l ≤ m - 2) :
    0 ≤ height ν γ cstar m l := by
  have h := (height_sub_mem (ν := ν) hγ hc hl le_rfl).1
  have h0 : height ν γ cstar m (m - 2) = 0 := by
    rw [height_eq_log_profile_div ν hγ hc le_rfl, show ((m - 2 : ℤ) : ℝ) + 2 = m by push_cast; ring,
      div_self (profile_pos hγ hc _).ne', Real.log_one]
  linarith

/-- `|r_i| ≤ 3^{l_+}` when `r_0 = 0` and `l_+ < m - 2`. -/
theorem gnsplit_norm_le_lp {m lp : ℤ} {k : ℕ} (hk : 1 ≤ k) (r : Fin k → Vec d) (n : Fin k → ℤ)
    (hr0 : r ⟨0, hk⟩ = 0) (hlp : ∀ i j, pairScale m (r i) (r j) (n i) (n j) ≤ lp) (hlt : lp < m - 2) (i : Fin k) :
    ‖r i‖ ≤ (3 : ℝ) ^ lp := by
  have h1 := hlp i ⟨0, hk⟩
  have := gndesc_norm_le_pairScale m (r i) (r ⟨0, hk⟩) (n i) (n ⟨0, hk⟩) (lt_of_le_of_lt h1 hlt)
  have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h1
  rw [hr0, sub_zero] at this
  rw [hr0] at h2
  exact this.trans h2

/-- The marginal-constant hypothesis of `gnsplit_propagate`, once `(1 - 2·3^{-h})^d ≥ 1/2`. -/
theorem gnsplit_core_marginal {lp h : ℤ} (hε : (1 / 2 : ℝ) ≤ (1 - 2 * (3 : ℝ) ^ (-h)) ^ d) :
    ((3 : ℝ) ^ (lp + h)) ^ d ≤ 2 * (2 * gnsplitCore lp h) ^ d := by
  have h3 : (3 : ℝ) ^ (lp + h) * (1 - 2 * (3 : ℝ) ^ (-h)) = 2 * gnsplitCore lp h := by
    unfold gnsplitCore
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_sub, mul_one]
    have : (3 : ℝ) ^ lp * 3 ^ h * (2 * 3 ^ (-h)) = 2 * 3 ^ lp := by
      rw [zpow_neg]
      field_simp
    linarith
  rw [← h3, mul_pow]
  have hp : 0 ≤ ((3 : ℝ) ^ (lp + h)) ^ d := by positivity
  nlinarith

end IntermittentField
