module

public import ScalarMultifractal.Oscillation.Window.Cell
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Oscillation.Sum.Count
import Mathlib.Analysis.SpecialFunctions.Log.Base
import ScalarMultifractal.Cells.Cover

/-!
# The geometry of the window of a cell near a compact set

`sections/06-pressure.tex:115-121` (proof of Proposition 6.5(a), Steps 2 and 3). For a cell `I` of scale `-m` and its
window `w` (scale `l = 2 - m`), `l_* = l + g` with `g = h + ⌈2 log₃(9m + 10)⌉`, `z_* = 3^{l_*} z` is a lattice point
nearest to the centre of `I`, `Q_* = z_* + □_{l_* + j_d}` and `U_* = z_* + □_{l_* + j_d + 4}`. The scale
`l_* + j_d + 4` of `U_*` is `-m'`, `m' = m - g - j_d - 6`. As in *The intermittent field*'s Lean text, `z_*` is any
lattice point within `3^{l_*}/2` of the centre in the sup norm, and all distances are sup distances.
-/

public section

open Homogenization AnomalousScaling AnomalousScaling.Root IntermittentField

namespace ScalarMultifractal.Oscillation.Window

variable {d : ℕ}

/-- `m' = m - g - j_d - 6 → ∞`: the scale of `U_*` is below any given `r` for large `m`. -/
theorem exists_scale_le (h jd : ℕ) (r : ℤ) : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
    ∀ g : ℤ, g = h + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉ → 2 - (m : ℤ) + g + jd + 4 ≤ r := by
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge (2 * (9 + h + jd + 2 * Real.log 36 - r : ℝ))
  refine ⟨m₁, fun m hm g hg ↦ ?_⟩
  have hmR : (m₁ : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (0 : ℝ) < 9 * m + 10 := by positivity
  have h1 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith only [Real.exp_one_lt_d9]
  have h2 : Real.log (9 * m + 10) ≤ (9 * m + 10) / 36 - 1 + Real.log 36 := by
    have := Real.log_le_sub_one_of_pos (show 0 < (9 * (m : ℝ) + 10) / 36 by positivity)
    rw [Real.log_div hx.ne' (by norm_num)] at this
    linarith only [this]
  have h3 : Real.logb 3 (9 * m + 10) ≤ Real.log (9 * m + 10) :=
    div_le_self (Real.log_nonneg (by linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])) h1
  have h4 := Int.ceil_lt_add_one (2 * Real.logb 3 (9 * (m : ℝ) + 10))
  have h5 : ((2 - (m : ℤ) + g + jd + 4 : ℤ) : ℝ) ≤ r := by
    rw [hg]
    push_cast
    linarith only [h2, h3, h4, hm₁, hmR]
  exact_mod_cast h5

/-- A point of the lattice `3^s ℤ^d` within `3^s/2` of `x` in every coordinate. -/
theorem exists_nearest (s : ℤ) (x : Vec d) :
    ∃ z : Fin d → ℤ, ∀ i, |x i - (3 : ℝ) ^ s * z i| ≤ (3 : ℝ) ^ s / 2 := by
  have h := Cells.mem_closure_cube_cellOf s x
  rw [Dimension.closure_cube_eq, mem_closedBall_iff_norm] at h
  exact ⟨cellOf s x, fun i ↦ (norm_le_pi_norm (x - latticePt s (cellOf s x)) i).trans h⟩

/-- **The geometry of the window near `K`.** Let the closed `δ`-neighbourhood of `K` lie in `D = □_0` (for a compact
`K ⊆ D` there is such a `δ`). For `m ≥ m₁(δ, h, j_d)`, every cell `I` of scale `-m` which meets `K` and every lattice point
`z_*` nearest to its centre: the scale of `U_*` is at most `0` (so `l_* ≤ 0`), `W_w ⊆ Q_* ⊆ U_* ⊆ D`, and `U_*` lies in the
closed neighbourhood of `K` of radius `3^{-m'} ≤ δ`. -/
theorem exists_window_geometry {K : Set (Vec d)} {δ : ℝ} (hδ : 0 < δ) (hK : Metric.cthickening δ K ⊆ cube 0 0)
    (h : ℕ) {jd : ℕ} (hjd : 1 ≤ jd) : ∃ m₁ : ℕ, 2 ≤ m₁ ∧ ∀ m : ℕ, m₁ ≤ m →
    ∀ g : ℤ, g = h + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉ →
    ∀ y : Fin d → ℤ, (cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ∩ K).Nonempty →
    ∀ z : Fin d → ℤ, (∀ i, |latticePt (-(m : ℤ)) y i - (3 : ℝ) ^ (2 - (m : ℤ) + g) * z i| ≤
      (3 : ℝ) ^ (2 - (m : ℤ) + g) / 2) →
    0 ≤ g ∧ 2 - (m : ℤ) + g + jd + 4 ≤ 0 ∧ (3 : ℝ) ^ (2 - (m : ℤ) + g + jd + 4) ≤ δ ∧
    (cellWindow m y).carrier ⊆ cube (latticePt (2 - (m : ℤ) + g) z) (2 - (m : ℤ) + g + jd) ∧
    cube (latticePt (2 - (m : ℤ) + g) z) (2 - (m : ℤ) + g + jd) ⊆
      cube (latticePt (2 - (m : ℤ) + g) z) (2 - (m : ℤ) + g + jd + 4) ∧
    cube (latticePt (2 - (m : ℤ) + g) z) (2 - (m : ℤ) + g + jd + 4) ⊆
      Metric.cthickening ((3 : ℝ) ^ (2 - (m : ℤ) + g + jd + 4)) K ∧
    cube (latticePt (2 - (m : ℤ) + g) z) (2 - (m : ℤ) + g + jd + 4) ⊆ cube 0 0 := by
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (3 : ℝ)⁻¹ < 1)
  obtain ⟨m₁, H⟩ := exists_scale_le h jd (-(r : ℤ))
  refine ⟨max 2 m₁, le_max_left _ _, fun m hm g hg y ⟨x, hxI, hxK⟩ z hz ↦ ?_⟩
  have hs := H m ((le_max_right _ _).trans hm) g hg
  have hg0 : 0 ≤ g := by
    rw [hg]
    refine add_nonneg (by positivity) (Int.ceil_nonneg (mul_nonneg zero_le_two (Real.logb_nonneg (by norm_num) ?_)))
    linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set l := 2 - (m : ℤ) + g with hl
  have h3l : (0 : ℝ) < 3 ^ l := by positivity
  have hδ' : (3 : ℝ) ^ (l + jd + 4) ≤ δ := by
    refine (zpow_le_zpow_right₀ (by norm_num) hs).trans ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact hr.le
  have hc : ‖latticePt (-(m : ℤ)) y - latticePt l z‖ ≤ (3 : ℝ) ^ l / 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 hz
  have hW : (cellWindow m y).carrier ⊆ cube (latticePt l z) (l + jd) := fun u hu ↦ by
    rw [cellWindow_carrier, mem_cube_iff_norm_sub_lt] at hu
    rw [mem_cube_iff_norm_sub_lt]
    have h1 := norm_sub_le_norm_sub_add_norm_sub u (latticePt (-(m : ℤ)) y) (latticePt l z)
    have h2 : (3 : ℝ) ^ (2 - (m : ℤ)) ≤ 3 ^ l := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 : (3 : ℝ) ^ (l + 1) ≤ 3 ^ (l + jd) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add_one₀ (by norm_num)] at h4
    linarith only [h1, hu, hc, h2, h4, h3l]
  have hQU : cube (latticePt l z) (l + jd) ⊆ cube (latticePt l z) (l + jd + 4) :=
    TwoLevel.chainA_cube_subset _ (by omega)
  have hxU : x ∈ cube (latticePt l z) (l + jd + 4) := by
    refine hQU (hW ?_)
    rw [cellWindow_carrier]
    exact TwoLevel.chainA_cube_subset _ (by omega) hxI
  have hUK : cube (latticePt l z) (l + jd + 4) ⊆ Metric.cthickening ((3 : ℝ) ^ (l + jd + 4)) K :=
    subset_closure.trans ((Cells.closure_cube_subset_closedBall (subset_closure hxU)).trans
      (Metric.closedBall_subset_cthickening hxK _))
  exact ⟨hg0, by omega, hδ', hW, hQU, hUK, hUK.trans ((Metric.cthickening_mono hδ' K).trans hK)⟩

/-! ### The cells of the scale of `U_*` which meet it -/

/-- A cube of scale `s` (of any centre) meets finitely many cells of scale `s`. -/
theorem finite_neighbours (x₀ : Vec d) (s : ℤ) :
    {v : Fin d → ℤ | (cube (latticePt s v) s ∩ cube x₀ s).Nonempty}.Finite ∧
      {v : Fin d → ℤ | (cube (latticePt s v) s ∩ cube x₀ s).Nonempty}.ncard ≤ 2 ^ d := by
  classical
  set T : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i ↦ {⌊x₀ i / (3 : ℝ) ^ s⌋, ⌊x₀ i / (3 : ℝ) ^ s⌋ + 1} with hT
  have h3 : (0 : ℝ) < 3 ^ s := by positivity
  have hsub : {v : Fin d → ℤ | (cube (latticePt s v) s ∩ cube x₀ s).Nonempty} ⊆ T := by
    rintro v ⟨x, hxv, hx⟩
    rw [mem_cube_iff_norm_sub_lt] at hxv hx
    refine Fintype.mem_piFinset.2 fun i ↦ ?_
    have h1 := abs_lt.1 ((norm_le_pi_norm (x - latticePt s v) i).trans_lt hxv)
    have h2 := abs_lt.1 ((norm_le_pi_norm (x - x₀) i).trans_lt hx)
    simp only [latticePt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    have h4 := Int.floor_le (x₀ i / (3 : ℝ) ^ s)
    have h5 := Int.lt_floor_add_one (x₀ i / (3 : ℝ) ^ s)
    rw [le_div_iff₀ h3] at h4
    rw [div_lt_iff₀ h3] at h5
    have h6 : (⌊x₀ i / (3 : ℝ) ^ s⌋ : ℝ) - 1 < v i :=
      lt_of_mul_lt_mul_right (by linarith only [h1.1, h1.2, h2.1, h2.2, h4]) h3.le
    have h7 : (v i : ℝ) < ⌊x₀ i / (3 : ℝ) ^ s⌋ + 2 :=
      lt_of_mul_lt_mul_right (by linarith only [h1.1, h1.2, h2.1, h2.2, h5]) h3.le
    have h8 : ⌊x₀ i / (3 : ℝ) ^ s⌋ - 1 < v i := by exact_mod_cast h6
    have h9 : v i < ⌊x₀ i / (3 : ℝ) ^ s⌋ + 2 := by exact_mod_cast h7
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  refine ⟨T.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub T.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset, hT, Fintype.card_piFinset]
  exact (Finset.prod_le_pow_card _ _ 2 fun i _ ↦ Finset.card_le_two).trans (by simp)

/-- The cells of scale `s ≤ 0` which meet a cube contained in `D` are cells of `D`. -/
theorem neighbour_mem_cellIndex {x₀ : Vec d} {s : ℤ} (hs : s ≤ 0) (hU : cube x₀ s ⊆ cube 0 0) {v : Fin d → ℤ}
    (hv : (cube (latticePt s v) s ∩ cube x₀ s).Nonempty) : v ∈ cellIndex d s 0 := by
  obtain ⟨x, hxv, hx⟩ := hv
  have h0 : latticePt 0 (0 : Fin d → ℤ) = 0 := by ext; simp [latticePt]
  have := Cells.cube_subset_of_mem hs (w := 0) (by rw [h0]; exact hU hx) hxv (Cells.latticePt_mem_cube s v)
  rw [h0, ← zero_add (latticePt s v)] at this
  exact TwoLevel.two_window_grid_centre_mem_iff.1 this

/-- **The multiplicity in Step 3.** A cell `I'` of the scale `s` of `U_*` meets `U_*(I)` for at most
`3^{d(m + s + 1)}` cells `I` of scale `-m`; with `s = -m'` this is `3^d 3^{d(m-m')}`. -/
theorem card_cells_of_neighbour_le {m : ℕ} {l s : ℤ} (hl : l ≤ s) (hs : -(m : ℤ) ≤ s) (v : Fin d → ℤ)
    (S : Finset (Fin d → ℤ)) (hS : ∀ y ∈ S, ∃ z : Fin d → ℤ,
      (∀ i, |latticePt (-(m : ℤ)) y i - (3 : ℝ) ^ l * z i| ≤ (3 : ℝ) ^ l / 2) ∧
        (cube (latticePt s v) s ∩ cube (latticePt l z) s).Nonempty) :
    S.card ≤ 3 ^ (d * ((m + s).toNat + 1)) := by
  refine exosc_card_le_of_close ((m + s).toNat + 1) 0 (fun i ↦ 3 ^ (m + s).toNat * v i) S fun y hy i ↦ ?_
  obtain ⟨z, hz, x, hxv, hx⟩ := hS y hy
  rw [mem_cube_iff_norm_sub_lt] at hxv hx
  have h1 := abs_lt.1 ((norm_le_pi_norm (x - latticePt s v) i).trans_lt hxv)
  have h2 := abs_lt.1 ((norm_le_pi_norm (x - latticePt l z) i).trans_lt hx)
  have h3 := abs_le.1 (hz i)
  have hls : (3 : ℝ) ^ l ≤ 3 ^ s := zpow_le_zpow_right₀ (by norm_num) hl
  have hm : (0 : ℝ) < 3 ^ (-(m : ℤ)) := by positivity
  have e : (3 : ℝ) ^ s = 3 ^ (-(m : ℤ)) * 3 ^ (m + s).toNat := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), Int.toNat_of_nonneg (by omega)]
    congr 1; ring
  simp only [latticePt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
  have h4 : 2 * |(3 : ℝ) ^ (m + s).toNat * v i - y i| < 3 ^ ((m + s).toNat + 1) := by
    refine lt_of_mul_lt_mul_left ?_ hm.le
    rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← abs_of_pos hm, ← abs_mul, abs_of_pos hm, mul_sub,
      ← mul_assoc, ← e, pow_succ, ← mul_assoc, ← e, ← lt_div_iff₀' two_pos, abs_lt]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hls]
  simp only [pow_zero, one_mul, add_zero]
  exact_mod_cast h4

end ScalarMultifractal.Oscillation.Window
