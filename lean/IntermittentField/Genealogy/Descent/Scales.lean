module

public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.pairScale
public import IntermittentField.Frozen.Defs.profile
import IntermittentField.Frozen.height_eq_log_profile_div
import IntermittentField.Heights.Profile

/-! # Heights and pair scales used in the genealogy (`06:9–12`, `06:36–40`)

* the height at a smaller outer scale, `H_{m'}(l) = H_m(l) - log (S_m / S_{m'})` and `H_{m'}(l) ≤ H_m(l)`
  (the remaining statements of `e.gen.lip` are `log_profile_sub_mem` and `height_sub_mem`);
* the three geometric properties of the pair scales (`e.gen.pairs`; the inequality
  `l_{ij'} ≤ max {l_ij, l_jj'} + 1` is `pairScale_le_max_add_one`).
-/

public section

open Homogenization AnomalousScaling

namespace IntermittentField

variable {d : ℕ} {ν γ cstar : ℝ}

/-- `H_{m'}(l) = H_m(l) - log (S_m / S_{m'})` for `l + 2 ≤ m' ≤ m`. -/
theorem gndesc_height_eq_sub (hγ : 0 < γ) (hc : 0 < cstar) {m m' l : ℤ} (hm' : l + 2 ≤ m')
    (hmm : m' ≤ m) :
    height ν γ cstar m' l = height ν γ cstar m l -
      Real.log (profile ν γ cstar m / profile ν γ cstar m') := by
  rw [height_eq_log_profile_div ν hγ hc (by omega), height_eq_log_profile_div ν hγ hc (by omega),
    Real.log_div (profile_pos hγ hc _).ne' (profile_pos hγ hc _).ne',
    Real.log_div (profile_pos hγ hc _).ne' (profile_pos hγ hc _).ne',
    Real.log_div (profile_pos hγ hc _).ne' (profile_pos hγ hc _).ne']
  ring

/-- The height does not decrease with the outer scale. -/
theorem gndesc_height_mono (hγ : 0 < γ) (hc : 0 < cstar) {m m' l : ℤ} (hm' : l + 2 ≤ m')
    (hmm : m' ≤ m) : height ν γ cstar m' l ≤ height ν γ cstar m l := by
  rw [height_eq_log_profile_div ν hγ hc (by omega), height_eq_log_profile_div ν hγ hc (by omega),
    Real.log_div (profile_pos hγ hc _).ne' (profile_pos hγ hc _).ne',
    Real.log_div (profile_pos hγ hc _).ne' (profile_pos hγ hc _).ne']
  have := (log_profile_sub_mem (ν := ν) hγ hc (x := (m' : ℝ)) (y := (m : ℝ))
    (by exact_mod_cast hmm)).1
  linarith

private theorem gndesc_pairRadius_pos (xi xj : Vec d) (ni nj : ℤ) :
    0 < max (max ((3 : ℝ) ^ ni) ((3 : ℝ) ^ nj)) ‖xi - xj‖ :=
  lt_max_of_lt_left (lt_max_of_lt_left (zpow_pos (by norm_num) _))

private theorem gndesc_cell_le_ceil (xi xj : Vec d) (ni nj : ℤ) :
    ni ≤ ⌈Real.logb 3 (max (max ((3 : ℝ) ^ ni) ((3 : ℝ) ^ nj)) ‖xi - xj‖)⌉ := by
  have : (ni : ℝ) ≤ Real.logb 3 (max (max ((3 : ℝ) ^ ni) ((3 : ℝ) ^ nj)) ‖xi - xj‖) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (gndesc_pairRadius_pos xi xj ni nj),
      Real.rpow_intCast]
    exact (le_max_left _ _).trans (le_max_left _ _)
  exact_mod_cast this.trans (Int.le_ceil _)

/-- The pair scale is at least the cell scales (`e.gen.pairs`, first inequality). -/
theorem gndesc_le_pairScale (m : ℤ) (xi xj : Vec d) {ni nj : ℤ} (hi : ni ≤ m - 2) (hj : nj ≤ m - 2) :
    max ni nj ≤ pairScale m xi xj ni nj := by
  refine le_min (max_le hi hj) (max_le (gndesc_cell_le_ceil xi xj ni nj) ?_)
  have := gndesc_cell_le_ceil xj xi nj ni
  rwa [max_comm ((3 : ℝ) ^ nj), norm_sub_rev] at this

/-- `|x_i - x_j|_∞ ≤ 3^{l_ij}` if `l_ij < m - 2` (`e.gen.pairs`). -/
theorem gndesc_norm_le_pairScale (m : ℤ) (xi xj : Vec d) (ni nj : ℤ)
    (h : pairScale m xi xj ni nj < m - 2) : ‖xi - xj‖ ≤ (3 : ℝ) ^ pairScale m xi xj ni nj := by
  have hl : pairScale m xi xj ni nj =
      ⌈Real.logb 3 (max (max ((3 : ℝ) ^ ni) ((3 : ℝ) ^ nj)) ‖xi - xj‖)⌉ := by
    unfold pairScale at h ⊢
    omega
  rw [hl]
  have hr := gndesc_pairRadius_pos xi xj ni nj
  calc ‖xi - xj‖ ≤ max (max ((3 : ℝ) ^ ni) ((3 : ℝ) ^ nj)) ‖xi - xj‖ := le_max_right _ _
    _ = (3 : ℝ) ^ Real.logb 3 (max (max ((3 : ℝ) ^ ni) ((3 : ℝ) ^ nj)) ‖xi - xj‖) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hr).symm
    _ ≤ (3 : ℝ) ^ ((⌈Real.logb 3 (max (max ((3 : ℝ) ^ ni) ((3 : ℝ) ^ nj)) ‖xi - xj‖)⌉ : ℤ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.le_ceil _)
    _ = _ := Real.rpow_intCast _ _

/-- `|x_i - x_j|_∞ > 3^{l_ij - 1}` if `l_ij > max {n_i, n_j}` (`e.gen.pairs`). -/
theorem gndesc_lt_norm_pairScale (m : ℤ) (xi xj : Vec d) (ni nj : ℤ)
    (h : max ni nj < pairScale m xi xj ni nj) :
    (3 : ℝ) ^ (pairScale m xi xj ni nj - 1) < ‖xi - xj‖ := by
  have hr := gndesc_pairRadius_pos xi xj ni nj
  have hle : pairScale m xi xj ni nj ≤
      ⌈Real.logb 3 (max (max ((3 : ℝ) ^ ni) ((3 : ℝ) ^ nj)) ‖xi - xj‖)⌉ := min_le_right _ _
  have h1 : ((pairScale m xi xj ni nj - 1 : ℤ) : ℝ) <
      Real.logb 3 (max (max ((3 : ℝ) ^ ni) ((3 : ℝ) ^ nj)) ‖xi - xj‖) := by
    have := Int.ceil_lt_add_one (Real.logb 3 (max (max ((3 : ℝ) ^ ni) ((3 : ℝ) ^ nj)) ‖xi - xj‖))
    have h2 : ((pairScale m xi xj ni nj : ℤ) : ℝ) ≤ ((⌈Real.logb 3
      (max (max ((3 : ℝ) ^ ni) ((3 : ℝ) ^ nj)) ‖xi - xj‖)⌉ : ℤ) : ℝ) := by exact_mod_cast hle
    push_cast
    linarith
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) hr, Real.rpow_intCast, lt_max_iff] at h1
  refine h1.resolve_left fun h3 ↦ ?_
  have hi : ni ≤ pairScale m xi xj ni nj - 1 := by omega
  have hj : nj ≤ pairScale m xi xj ni nj - 1 := by omega
  exact absurd h3 (not_lt.2 (max_le (zpow_le_zpow_right₀ (by norm_num) hi)
    (zpow_le_zpow_right₀ (by norm_num) hj)))


end IntermittentField
