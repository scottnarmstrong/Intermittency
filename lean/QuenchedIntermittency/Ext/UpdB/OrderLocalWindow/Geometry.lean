module

public import AnomalousScaling.Frozen.Defs.cube
public import QuenchedIntermittency.Window.Lower.Net.Points
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Block.Decoupling.Reindex

/-! # Geometry of the localization points

`sections/12-order.tex:498` (Step 8.4): the localization points are points of the coarse lattice `3^m ℤ^d`,
`m = l' + 6 + j_d`, so that the cubes `x_v + □_m` are cells; the averages over the cells of the small cubes
`x_v + □_{l'}` are still controlled by the average over the far cells. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.OrderLocalWindow

variable {d : ℕ}

/-- The average over the cells of a small cube with the same centre is at most the volume ratio times the
average over the cells of the large one. -/
private theorem cellAvg_dcScale_le {n lp m : ℤ} (hn : n ≤ lp) (hm : lp ≤ m) (z : Fin d → ℤ)
    (f : (Fin d → ℤ) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (cellAvg (lowCellsOf n lp (dcScale lp m z)) fun y ↦ f y) ≤
      ((3 : ℝ) ^ (m - lp)) ^ d * cellAvg (lowCellsOf n m z) fun y ↦ f y := by
  have hsub : lowCellsOf n lp (dcScale lp m z) ⊆ lowCellsOf n m z := by
    intro y (hy : latticePt n y ∈ cube (latticePt lp (dcScale lp m z)) lp)
    rw [latticePt_dcScale hm] at hy
    exact TwoLevel.chainA_cube_subset _ hm hy
  have hfin := lowCellsOf_finite (hn.trans hm) z
  rw [cellAvg, cellAvg, finsum_set_coe_eq_finsum_mem (lowCellsOf n lp (dcScale lp m z)) (f := f),
    finsum_set_coe_eq_finsum_mem (lowCellsOf n m z) (f := f), Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    qiwinlowA_ncard_cells hn, qiwinlowA_ncard_cells (hn.trans hm)]
  have hsum : ∑ᶠ y ∈ lowCellsOf n lp (dcScale lp m z), f y ≤ ∑ᶠ y ∈ lowCellsOf n m z, f y := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfin.subset hsub), finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.2 hsub)
      fun y _ _ ↦ hf y
  have he : (3 : ℝ) ^ (m - n) = 3 ^ (m - lp) * 3 ^ (lp - n) := by
    rw [← zpow_add₀ three_ne_zero]; congr 1; ring
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq ?_
  rw [he, mul_pow]
  field_simp

/-- The average over the far cells controls the averages over the cells of the small cubes at the coarse
localization points. -/
theorem average_small_cubes_le (hd : 2 ≤ d) {n lp m l : ℤ} (hn : n ≤ lp) (hlm : lp ≤ m) (hm : m ≤ l - 5)
    (hbig : 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - m).toNat) (uJ : Fin d → ℤ)
    [Fintype (qiwinlowA_points l m 0 uJ)] (f : (Fin d → ℤ) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    qiwinlowA_density d * (((3 : ℝ) ^ (m - lp)) ^ d)⁻¹ *
        ((∑ z : qiwinlowA_points l m 0 uJ, cellAvg (lowCellsOf n lp (dcScale lp m z.1)) fun y ↦ f y) /
          Fintype.card (qiwinlowA_points l m 0 uJ)) ≤
      cellAvg {y | latticePt n y ∈ lowFarRegion l 0 uJ} fun y ↦ f y := by
  have hρ := qiwinlowA_density_pos d
  have h := qiwinlowA_average hd (hn.trans hlm) hm hbig 0 uJ f hf
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card] at h
  refine le_trans ?_ h
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hρ.le
  rw [inv_mul_le_iff₀ (by positivity), ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ ↦ cellAvg_dcScale_le hn hlm z.1 f hf)
    (Nat.cast_nonneg _)

/-- The small cube is at distance `√d 3^k` from the complement of the concentric cube of scale `k + j`, if
`1 + 2 √d ≤ 3^j`. -/
theorem distance_cube_compl {j : ℕ} (hj : 1 + 2 * Real.sqrt d ≤ (3 : ℝ) ^ j) (x : Vec d) (k : ℤ) :
    ∀ y ∈ cube x k, ∀ y' ∉ cube x (k + j), Real.sqrt d * (3 : ℝ) ^ k ≤ vecNorm (y - y') := by
  intro y hy y' hy'
  rw [mem_cube_iff_norm_sub_lt] at hy hy'
  have hk : (0 : ℝ) < 3 ^ k := zpow_pos three_pos _
  rw [not_lt, zpow_add₀ three_ne_zero, zpow_natCast] at hy'
  have h₁ := norm_le_vecNorm (y - y')
  have h₂ : ‖y' - x‖ ≤ ‖y - y'‖ + ‖y - x‖ := by
    rw [norm_sub_rev y y']
    simpa using norm_add_le (y' - y) (y - x)
  have h₃ := mul_le_mul_of_nonneg_right hj hk.le
  linarith only [h₁, h₂, h₃, hy, hy']

end QuenchedIntermittency.OrderLocalWindow
