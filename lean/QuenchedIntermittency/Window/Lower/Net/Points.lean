module

public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import Mathlib.Data.Set.Card.Arithmetic

/-! # Proposition 6.3 Step 2: localization (`04-window.tex:75`)

`l` is the scale of the cell `Q = x_Q + □_l` of the far-cell sets of (e.win.far), as in
`Lower/Cells/Far.lean` (the paper's window is `□_{l+2}`, so the paper's `l` is `l + 2` here, and the
far cells have scale `l - 5`). `lp` is the paper's `l' = l_paper - k_in`.

`qiwinlowA_points l lp zQ uJ` is the paper's set `𝒱`, as the indices `z` of the points
`x_v = 3^{l'} z ∈ s_d 3^{l'} ℤ^d` which lie in a far cell `K` at `|·|_∞`-distance at least
`10 · 3^{l'}` from `∂K`. The cells of `I_v = x_v + □_{l'}` are `lowCellsOf n lp z`. -/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm)
open AnomalousScaling

namespace QuenchedIntermittency

variable {d : ℕ}

/-- `s_d = ⌈10 + 18 √d⌉` (`04-window.tex:71`). -/
noncomputable def qiwinlowA_radius (d : ℕ) : ℕ := ⌈10 + 18 * Real.sqrt d⌉₊

/-- `c_d = (4/5) (4 s_d)^{-d}` (`04-window.tex:71`). -/
noncomputable def qiwinlowA_density (d : ℕ) : ℝ :=
  4 / 5 * ((4 * (qiwinlowA_radius d : ℝ)) ^ d)⁻¹

/-- `c_d > 0`. -/
theorem qiwinlowA_density_pos (d : ℕ) : 0 < qiwinlowA_density d := by
  have : (0 : ℝ) < qiwinlowA_radius d :=
    Nat.cast_pos.2 (Nat.ceil_pos.2 (by positivity))
  unfold qiwinlowA_density
  positivity

/-- The localization points `𝒱` of Step 2 (`04-window.tex:75`), as indices of points of
`3^{l'} ℤ^d`: the multiples of `s_d` which lie in a far cell `K` at `|·|_∞`-distance at least
`10 · 3^{l'}` from `∂K`. -/
def qiwinlowA_points (l lp : ℤ) (zQ uJ : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {z | (∀ i, (qiwinlowA_radius d : ℤ) ∣ z i) ∧ ∃ u ∈ lowFarIndex l zQ uJ,
    ∀ i, |latticePt lp z i - latticePt (l - 5) u i| ≤ (3 : ℝ) ^ (l - 5) / 2 - 10 * 3 ^ lp}

/-- The cells of scale `n` of `𝒪^far` are the cells of scale `n` of the far cells. -/
theorem qiwinlowA_farCells (n l : ℤ) (zQ uJ : Fin d → ℤ) :
    {y | latticePt n y ∈ lowFarRegion l zQ uJ} =
      ⋃ u ∈ lowFarIndex l zQ uJ, lowCellsOf n (l - 5) u := by
  ext y
  simp [lowFarRegion, lowCellsOf]

/-- A far cell lies in `x_Q + □_l`. -/
theorem qiwinlowA_farCube_subset {l : ℤ} {zQ uJ u : Fin d → ℤ} (hu : u ∈ lowFarIndex l zQ uJ) :
    cube (latticePt (l - 5) u) (l - 5) ⊆ cube (latticePt l zQ) l := by
  have hl : l - 5 ≤ l := by omega
  have hu' : u ∈ lowCellsOf (l - 5) l zQ := hu.1
  rw [lowCellsOf_eq_image hl] at hu'
  obtain ⟨z, hz, rfl⟩ := hu'
  rw [latticePt_add_lowShift hl]
  exact cube_add_cell_subset _ hl hz

/-- There are finitely many far cells. -/
theorem qiwinlowA_far_finite (l : ℤ) (zQ uJ : Fin d → ℤ) : (lowFarIndex l zQ uJ).Finite :=
  (lowCellsOf_finite (show l - 5 ≤ l by omega) zQ).subset fun _ hu ↦ hu.1

/-- The number of cells of scale `n` in a cube of scale `s`. -/
theorem qiwinlowA_ncard_cells {n s : ℤ} (hns : n ≤ s) (u : Fin d → ℤ) :
    ((lowCellsOf n s u).ncard : ℝ) = ((3 : ℝ) ^ (s - n)) ^ d := by
  rw [lowCellsOf_ncard hns, TwoLevel.ncard_cellIndex_eq_pow hns]
  conv_rhs => rw [← Int.toNat_of_nonneg (sub_nonneg.2 hns), zpow_natCast]
  rw [← pow_mul, mul_comm d, Nat.cast_pow, Nat.cast_ofNat]

/-- At least four fifths of the `243^d` cells are far from the cell `J` (`04-window.tex:28`). -/
theorem qiwinlowA_far_card (hd : 2 ≤ d) (l : ℤ) (zQ uJ : Fin d → ℤ) :
    4 / 5 * (243 : ℝ) ^ d ≤ ((lowFarIndex l zQ uJ).ncard : ℝ) := by
  classical
  have hl : l - 5 ≤ l := by omega
  set near : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i ↦ Finset.Icc (uJ i - 45) (uJ i + 45) with hnear
  have hncard : near.card = 91 ^ d := by
    have h : ∀ i, (Finset.Icc (uJ i - 45) (uJ i + 45)).card = 91 := fun i ↦ by
      rw [Int.card_Icc]
      omega
    simp [hnear, h]
  have hsub : lowCellsOf (l - 5) l zQ \ near ⊆ lowFarIndex l zQ uJ := by
    rintro u ⟨hu, hfar⟩
    refine ⟨hu, ?_⟩
    simp only [hnear, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hfar
    obtain ⟨i, hi⟩ := hfar
    exact ⟨i, le_abs.2 (by omega)⟩
  have h1 := (Set.le_ncard_sdiff (near : Set (Fin d → ℤ)) (lowCellsOf (l - 5) l zQ)).trans
    (Set.ncard_le_ncard hsub (qiwinlowA_far_finite l zQ uJ))
  rw [Set.ncard_coe_finset, hncard, tsub_le_iff_right] at h1
  have h2 : ((lowCellsOf (l - 5) l zQ).ncard : ℝ) = 243 ^ d := by
    rw [qiwinlowA_ncard_cells hl, show l - (l - 5) = 5 by ring]
    norm_num
  have h3 : 5 * (91 : ℝ) ^ d ≤ 243 ^ d := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [pow_add, pow_add, ← mul_assoc]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (by positivity) (by positivity)
  have h4 : (243 : ℝ) ^ d ≤ (lowFarIndex l zQ uJ).ncard + 91 ^ d := by
    rw [← h2]
    exact_mod_cast h1
  linarith only [h3, h4]

/-- At least four fifths of the cells of scale `n` of `x_Q + □_l` lie in `𝒪^far`. -/
theorem qiwinlowA_farCells_card (hd : 2 ≤ d) {n l : ℤ} (hnl : n ≤ l - 5) (zQ uJ : Fin d → ℤ) :
    4 / 5 * ((cellIndex d n l).ncard : ℝ) ≤
      ({y | latticePt n y ∈ lowFarRegion l zQ uJ}.ncard : ℝ) := by
  have hI : ((cellIndex d n l).ncard : ℝ) = ((3 : ℝ) ^ (l - n)) ^ d := by
    rw [← lowCellsOf_ncard (show n ≤ l by omega) 0, qiwinlowA_ncard_cells (show n ≤ l by omega)]
  rw [hI]
  have hfar := qiwinlowA_far_finite l zQ uJ
  have hcard : {y | latticePt n y ∈ lowFarRegion l zQ uJ}.ncard =
      (lowFarIndex l zQ uJ).ncard * (cellIndex d n (l - 5)).ncard := by
    rw [qiwinlowA_farCells, Set.Finite.ncard_biUnion hfar (fun u _ ↦ lowCellsOf_finite hnl u)
      fun u _ u' _ h ↦ lowCellsOf_disjoint n (l - 5) h,
      finsum_mem_congr rfl fun u _ ↦ lowCellsOf_ncard hnl u,
      finsum_mem_eq_finite_toFinset_sum _ hfar, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hfar]
  have h5 : ((cellIndex d n (l - 5)).ncard : ℝ) = ((3 : ℝ) ^ (l - 5 - n)) ^ d := by
    rw [← lowCellsOf_ncard hnl 0, qiwinlowA_ncard_cells hnl]
  have h6 : (3 : ℝ) ^ (l - n) = 243 * 3 ^ (l - 5 - n) := by
    rw [show (243 : ℝ) = 3 ^ (5 : ℤ) by norm_num, ← zpow_add₀ three_ne_zero]
    ring_nf
  rw [hcard, Nat.cast_mul, h5, h6, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (qiwinlowA_far_card hd l zQ uJ) (by positivity)

/-- The geometry of a localization point `x_v` (`04-window.tex:75`): `W_v = x_v + □_{l'+2}` lies in
a far cell, `x_v` lies in the central cube `x_Q + □_l`, and `x_v + □_{l'+4}` lies in the window
`x_Q + □_{l+2}`. -/
theorem qiwinlowA_points_spec {l lp : ℤ} (hlp : lp ≤ l - 5) {zQ uJ z : Fin d → ℤ}
    (hz : z ∈ qiwinlowA_points l lp zQ uJ) :
    ∃ u ∈ lowFarIndex l zQ uJ,
      cube (latticePt lp z) (lp + 2) ⊆ cube (latticePt (l - 5) u) (l - 5) ∧
      latticePt lp z ∈ cube (latticePt l zQ) l ∧
      cube (latticePt lp z) (lp + 4) ⊆ cube (latticePt l zQ) (l + 2) := by
  obtain ⟨-, u, hu, hmargin⟩ := hz
  have h0 : (0 : ℝ) < 3 ^ lp := zpow_pos three_pos _
  have h2 : (3 : ℝ) ^ (lp + 2) = 9 * 3 ^ lp := by
    rw [zpow_add₀ three_ne_zero]
    norm_num
    ring
  have h4 : (3 : ℝ) ^ (lp + 4) = 81 * 3 ^ lp := by
    rw [zpow_add₀ three_ne_zero]
    norm_num
    ring
  have hl : (3 : ℝ) ^ (l + 2) = 9 * 3 ^ l := by
    rw [zpow_add₀ three_ne_zero]
    norm_num
    ring
  have h5 : (3 : ℝ) ^ (l - 5) ≤ 3 ^ l := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h6 : (3 : ℝ) ^ lp ≤ 3 ^ l := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hK : cube (latticePt lp z) (lp + 2) ⊆ cube (latticePt (l - 5) u) (l - 5) := by
    rw [TwoLevel.chain_cube_eq_pi, TwoLevel.chain_cube_eq_pi]
    refine Set.pi_mono fun i _ ↦ Set.Ioo_subset_Ioo ?_ ?_ <;>
      linarith only [(abs_le.1 (hmargin i)).1, (abs_le.1 (hmargin i)).2, h2, h0]
  have hxK : latticePt lp z ∈ cube (latticePt (l - 5) u) (l - 5) := by
    refine hK ?_
    rw [TwoLevel.chain_cube_eq_pi, Set.mem_univ_pi]
    intro i
    have := zpow_pos (three_pos (α := ℝ)) (lp + 2)
    constructor <;> linarith only [this]
  have hxQ := qiwinlowA_farCube_subset hu hxK
  refine ⟨u, hu, hK, hxQ, ?_⟩
  rw [TwoLevel.chain_cube_eq_pi, Set.mem_univ_pi] at hxQ
  rw [TwoLevel.chain_cube_eq_pi, TwoLevel.chain_cube_eq_pi]
  refine Set.pi_mono fun i _ ↦ Set.Ioo_subset_Ioo ?_ ?_
  all_goals
    have h7 : (3 : ℝ) ^ (lp + 4) ≤ 3 ^ l / 3 := by
      have : (3 : ℝ) ^ lp ≤ 3 ^ l / 243 := by
        have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hlp
        rw [zpow_sub₀ three_ne_zero] at this
        norm_num at this
        exact this
      linarith only [this, h4]
    have h8 : (0 : ℝ) < 3 ^ l := zpow_pos three_pos _
    linarith only [(hxQ i).1, (hxQ i).2, hl, h7, h8]

/-- The cells of `I_v = x_v + □_{l'}` are cells of a far cell. -/
theorem qiwinlowA_cells_subset {n l lp : ℤ} (hlp : lp ≤ l - 5) {zQ uJ z : Fin d → ℤ}
    (hz : z ∈ qiwinlowA_points l lp zQ uJ) :
    lowCellsOf n lp z ⊆ {y | latticePt n y ∈ lowFarRegion l zQ uJ} := by
  obtain ⟨u, hu, hK, -⟩ := qiwinlowA_points_spec hlp hz
  intro y hy
  rw [qiwinlowA_farCells]
  refine Set.mem_biUnion hu (hK (?_ : latticePt n y ∈ cube (latticePt lp z) (lp + 2)))
  have h := cube_sub_two_subset (latticePt lp z) (lp + 2)
  rw [add_sub_cancel_right] at h
  exact h hy

/-- The cubes `W_v = x_v + □_{l'+2}` of distinct localization points are at distance at least
`√d 3^{l'+2}` (`04-window.tex:75`), the range of dependence of the shells of scale `≤ l' + 2`. -/
theorem qiwinlowA_points_separated {l lp : ℤ} {zQ uJ z z' : Fin d → ℤ}
    (hz : z ∈ qiwinlowA_points l lp zQ uJ) (hz' : z' ∈ qiwinlowA_points l lp zQ uJ)
    (hne : z ≠ z') :
    ∀ x ∈ cube (latticePt lp z) (lp + 2), ∀ x' ∈ cube (latticePt lp z') (lp + 2),
      Real.sqrt d * (3 : ℝ) ^ (lp + 2) ≤ vecNorm (x - x') := by
  intro x hx x' hx'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have h0 : (0 : ℝ) < 3 ^ lp := zpow_pos three_pos _
  have h2 : (3 : ℝ) ^ (lp + 2) = 9 * 3 ^ lp := by
    rw [zpow_add₀ three_ne_zero]
    norm_num
    ring
  have hs : (qiwinlowA_radius d : ℝ) ≤ |(z i : ℝ) - z' i| := by
    have h := Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hi))
      ((dvd_abs _ _).2 (dvd_sub (hz.1 i) (hz'.1 i)))
    exact_mod_cast h
  have hrad : 10 + 18 * Real.sqrt d ≤ qiwinlowA_radius d := Nat.le_ceil _
  have hcentre : (qiwinlowA_radius d : ℝ) * 3 ^ lp ≤ |latticePt lp z i - latticePt lp z' i| := by
    simp only [latticePt, Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_of_pos h0, mul_comm]
    exact mul_le_mul_of_nonneg_left hs h0.le
  rw [TwoLevel.chain_cube_eq_pi, Set.mem_univ_pi] at hx hx'
  have hcoord : |latticePt lp z i - latticePt lp z' i| - 3 ^ (lp + 2) ≤ |x i - x' i| := by
    have h1 : |x i - latticePt lp z i| ≤ 3 ^ (lp + 2) / 2 :=
      abs_le.2 ⟨by linarith only [(hx i).1], by linarith only [(hx i).2]⟩
    have h1' : |x' i - latticePt lp z' i| ≤ 3 ^ (lp + 2) / 2 :=
      abs_le.2 ⟨by linarith only [(hx' i).1], by linarith only [(hx' i).2]⟩
    have t1 := abs_sub_le (latticePt lp z i) (x i) (latticePt lp z' i)
    have t2 := abs_sub_le (x i) (x' i) (latticePt lp z' i)
    rw [abs_sub_comm (latticePt lp z i) (x i)] at t1
    linarith only [t1, t2, h1, h1']
  have hnorm : |x i - x' i| ≤ vecNorm (x - x') :=
    PiLp.norm_apply_le (WithLp.toLp 2 (x - x')) i
  refine le_trans ?_ (hcoord.trans hnorm)
  have := mul_le_mul_of_nonneg_right hrad h0.le
  have := mul_nonneg (Real.sqrt_nonneg d) h0.le
  rw [h2]
  linarith

/-- The localization points lie among the points of `3^{l'}ℤ^d ∩ (x_Q + □_l)`. -/
theorem qiwinlowA_points_finite {l lp : ℤ} (hlp : lp ≤ l - 5) (zQ uJ : Fin d → ℤ) :
    (qiwinlowA_points l lp zQ uJ).Finite :=
  (lowCellsOf_finite (show lp ≤ l by omega) zQ).subset fun _ hz ↦ by
    obtain ⟨-, -, -, h, -⟩ := qiwinlowA_points_spec hlp hz
    exact h

/-- `#𝒱 ≥ c_d 3^{d (l - l')}` (`04-window.tex:75`; here `l - l' = k_in - 2` for the paper's `l`),
once the far cells are large: `40 s_d ≤ 3^{l - 5 - l'}`. -/
theorem qiwinlowA_points_card (hd : 2 ≤ d) {l lp : ℤ} (hlp : lp ≤ l - 5)
    (hbig : 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - lp).toNat) (zQ uJ : Fin d → ℤ) :
    qiwinlowA_density d * ((3 : ℝ) ^ (l - lp)) ^ d ≤
      ((qiwinlowA_points l lp zQ uJ).ncard : ℝ) := by
  set s := qiwinlowA_radius d with hs
  set L := 3 ^ (l - 5 - lp).toNat with hL
  have hs0 : 0 < s := Nat.ceil_pos.2 (by positivity)
  -- `L = 2 M + 21`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, L = 2 * M + 21 := by
    have hodd : Odd L := Odd.pow ⟨1, rfl⟩
    obtain ⟨a, ha⟩ := hodd
    exact ⟨a - 10, by omega⟩
  set k := (2 * M + 1) / s with hk
  have hzL : (3 : ℝ) ^ (l - 5) = L * 3 ^ lp := by
    rw [hL, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      ← zpow_add₀ three_ne_zero]
    ring_nf
  -- the points of one far cell
  let pt (u : Fin d → ℤ) (w : Fin d → Fin k) : Fin d → ℤ := fun i ↦
    s * ((L * u i - M + s - 1) / s + (w i : ℕ))
  have hpt (u : Fin d → ℤ) (w : Fin d → Fin k) (i : Fin d) : |pt u w i - L * u i| ≤ M := by
    have hw : s * (w i : ℕ) + s ≤ 2 * M + 1 := by
      rw [← mul_add_one]
      exact (Nat.mul_le_mul_left s (w i).2).trans (Nat.mul_div_le _ _)
    have hw' : (s : ℤ) * (w i : ℕ) + s ≤ 2 * M + 1 := by exact_mod_cast hw
    have hw0 : 0 ≤ (s : ℤ) * (w i : ℕ) := by positivity
    have h1 := Int.mul_ediv_add_emod (L * u i - M + s - 1) s
    have h2 := Int.emod_nonneg (L * u i - M + s - 1) (show (s : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (L * u i - M + s - 1) (show (0 : ℤ) < s by omega)
    rw [abs_le]
    simp only [pt, mul_add]
    constructor <;> omega
  have hmem : ∀ p ∈ lowFarIndex l zQ uJ ×ˢ (Set.univ : Set (Fin d → Fin k)),
      pt p.1 p.2 ∈ qiwinlowA_points l lp zQ uJ := by
    rintro ⟨u, w⟩ ⟨hu, -⟩
    refine ⟨fun i ↦ dvd_mul_right _ _, u, hu, fun i ↦ ?_⟩
    have h : |((pt u w i : ℤ) : ℝ) - L * u i| ≤ M := by exact_mod_cast hpt u w i
    have h0 : (0 : ℝ) < 3 ^ lp := zpow_pos three_pos _
    have hM' : (L : ℝ) = 2 * M + 21 := by exact_mod_cast hM
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, hzL]
    rw [show (3 : ℝ) ^ lp * (pt u w i : ℝ) - L * 3 ^ lp * (u i : ℝ) =
        3 ^ lp * ((pt u w i : ℝ) - L * u i) by ring, abs_mul, abs_of_pos h0]
    calc (3 : ℝ) ^ lp * |(pt u w i : ℝ) - L * u i| ≤ 3 ^ lp * M :=
          mul_le_mul_of_nonneg_left h h0.le
      _ ≤ _ := by rw [hM']; linarith only [h0]
  have hinj : Set.InjOn (fun p : (Fin d → ℤ) × (Fin d → Fin k) ↦ pt p.1 p.2)
      (lowFarIndex l zQ uJ ×ˢ Set.univ) := by
    rintro ⟨u, w⟩ - ⟨u', w'⟩ - h
    have hu : u = u' := by
      funext i
      have h1 := hpt u w i
      have h2 := hpt u' w' i
      rw [show pt u w i = pt u' w' i from congrFun h i] at h1
      have h3 : |(L : ℤ) * (u i - u' i)| < L * 1 := by
        rw [mul_sub, mul_one]
        refine (abs_sub_le _ (pt u' w' i) _).trans_lt ?_
        rw [abs_sub_comm ((L : ℤ) * u i)]
        omega
      rw [abs_mul, Nat.abs_cast] at h3
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (lt_of_mul_lt_mul_left h3 (by positivity)))
    subst hu
    refine Prod.ext rfl (funext fun i ↦ Fin.ext ?_)
    have := mul_left_cancel₀ (show (s : ℤ) ≠ 0 by omega) (congrFun h i)
    exact_mod_cast add_left_cancel this
  have hcount := Set.ncard_le_ncard_of_injOn _ hmem hinj (qiwinlowA_points_finite hlp zQ uJ)
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin] at hcount
  have hk' : (L : ℝ) / (4 * s) ≤ k := by
    have h1 : 2 * M + 1 < s * (k + 1) := Nat.lt_mul_div_succ _ hs0
    have h2 : (2 * M + 1 : ℝ) < s * (k + 1) := by exact_mod_cast h1
    have h3 : (40 * s : ℝ) ≤ L := by exact_mod_cast hbig
    have h4 : (L : ℝ) = 2 * M + 21 := by exact_mod_cast hM
    have h5 : (1 : ℝ) ≤ s := by exact_mod_cast hs0
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h243 : (3 : ℝ) ^ (l - lp) = 243 * L := by
    rw [show (243 : ℝ) = 3 ^ (5 : ℤ) by norm_num, hL, Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ three_ne_zero]
    ring_nf
  calc qiwinlowA_density d * ((3 : ℝ) ^ (l - lp)) ^ d
      = 4 / 5 * 243 ^ d * ((L : ℝ) / (4 * s)) ^ d := by
        rw [h243, qiwinlowA_density, ← hs, mul_pow, div_pow]
        ring
    _ ≤ (lowFarIndex l zQ uJ).ncard * (k : ℝ) ^ d :=
        mul_le_mul (qiwinlowA_far_card hd l zQ uJ) (pow_le_pow_left₀ (by positivity) hk' d)
          (by positivity) (by positivity)
    _ ≤ _ := by exact_mod_cast hcount

/-- **Step 2** (`04-window.tex:75`): "an average over the cells of `𝒪^far` of a nonnegative
function is at least `c_d` times the average over `v ∈ 𝒱` of its averages over `𝒞_n(I_v)`". -/
theorem qiwinlowA_average (hd : 2 ≤ d) {n l lp : ℤ} (hnlp : n ≤ lp) (hlp : lp ≤ l - 5)
    (hbig : 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - lp).toNat) (zQ uJ : Fin d → ℤ)
    (f : (Fin d → ℤ) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    qiwinlowA_density d *
        ((∑ᶠ z ∈ qiwinlowA_points l lp zQ uJ, cellAvg (lowCellsOf n lp z) fun y ↦ f y) /
          (qiwinlowA_points l lp zQ uJ).ncard) ≤
      cellAvg {y | latticePt n y ∈ lowFarRegion l zQ uJ} fun y ↦ f y := by
  classical
  set V := qiwinlowA_points l lp zQ uJ with hVdef
  set C := {y | latticePt n y ∈ lowFarRegion l zQ uJ} with hCdef
  have hVfin : V.Finite := qiwinlowA_points_finite hlp zQ uJ
  have hCsub : C ⊆ lowCellsOf n l zQ := by
    rw [hCdef, qiwinlowA_farCells]
    exact Set.iUnion₂_subset fun u hu y hy ↦ qiwinlowA_farCube_subset hu hy
  have hCfin : C.Finite := (lowCellsOf_finite (show n ≤ l by omega) zQ).subset hCsub
  have hIfin (z : Fin d → ℤ) : (lowCellsOf n lp z).Finite := lowCellsOf_finite hnlp z
  set m : ℝ := ((3 : ℝ) ^ (lp - n)) ^ d with hm
  have hm0 : 0 < m := pow_pos (zpow_pos three_pos _) _
  have havg (z : Fin d → ℤ) :
      (cellAvg (lowCellsOf n lp z) fun y ↦ f y) = (∑ᶠ y ∈ lowCellsOf n lp z, f y) / m := by
    rw [cellAvg, finsum_set_coe_eq_finsum_mem, Nat.card_coe_set_eq, qiwinlowA_ncard_cells hnlp]
  have hsum : ∑ᶠ z ∈ V, ∑ᶠ y ∈ lowCellsOf n lp z, f y ≤ ∑ᶠ y ∈ C, f y := by
    rw [← finsum_mem_biUnion (fun z _ z' _ h ↦ lowCellsOf_disjoint n lp h) hVfin fun z _ ↦ hIfin z,
      finsum_mem_eq_finite_toFinset_sum _ (hVfin.biUnion fun z _ ↦ hIfin z),
      finsum_mem_eq_finite_toFinset_sum _ hCfin]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.2
      (Set.iUnion₂_subset fun z hz ↦ qiwinlowA_cells_subset hlp hz)) fun y _ _ ↦ hf y
  have hVcard := qiwinlowA_points_card hd hlp hbig zQ uJ
  have hV0 : (0 : ℝ) < V.ncard :=
    (mul_pos (qiwinlowA_density_pos d) (pow_pos (zpow_pos three_pos _) _)).trans_le hVcard
  have hC0 : (0 : ℝ) < C.ncard := by
    refine lt_of_lt_of_le (mul_pos (by norm_num) ?_)
      (qiwinlowA_farCells_card hd (show n ≤ l - 5 by omega) zQ uJ)
    rw [← lowCellsOf_ncard (show n ≤ l by omega) 0]
    exact_mod_cast lowCellsOf_ncard_pos (show n ≤ l by omega) (0 : Fin d → ℤ)
  have hCcard : (C.ncard : ℝ) ≤ ((3 : ℝ) ^ (l - lp)) ^ d * m := by
    refine (Nat.cast_le.2 (Set.ncard_le_ncard hCsub
      (lowCellsOf_finite (show n ≤ l by omega) zQ))).trans_eq ?_
    rw [qiwinlowA_ncard_cells (show n ≤ l by omega), hm, ← mul_pow, ← zpow_add₀ three_ne_zero,
      sub_add_sub_cancel]
  have hkey : qiwinlowA_density d * C.ncard ≤ V.ncard * m := by
    refine (mul_le_mul_of_nonneg_left hCcard (qiwinlowA_density_pos d).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hVcard hm0.le
  have hCavg : (cellAvg C fun y ↦ f y) = (∑ᶠ y ∈ C, f y) / C.ncard := by
    rw [cellAvg, finsum_set_coe_eq_finsum_mem, Nat.card_coe_set_eq]
  rw [finsum_mem_congr rfl fun z _ ↦ havg z, hCavg, finsum_mem_eq_finite_toFinset_sum _ hVfin,
    ← Finset.sum_div, ← finsum_mem_eq_finite_toFinset_sum _ hVfin]
  have hF : (0 : ℝ) ≤ ∑ᶠ y ∈ C, f y := finsum_nonneg fun y ↦ finsum_nonneg fun _ ↦ hf y
  have hG := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum hm0.le) hV0.le
  refine (mul_le_mul_of_nonneg_left hG (qiwinlowA_density_pos d).le).trans ?_
  rw [div_div, mul_div_assoc', div_le_div_iff₀ (mul_pos hm0 hV0) hC0]
  calc qiwinlowA_density d * (∑ᶠ y ∈ C, f y) * C.ncard
      = (∑ᶠ y ∈ C, f y) * (qiwinlowA_density d * C.ncard) := by ring
    _ ≤ (∑ᶠ y ∈ C, f y) * (V.ncard * m) := mul_le_mul_of_nonneg_left hkey hF
    _ = _ := by ring

end QuenchedIntermittency
