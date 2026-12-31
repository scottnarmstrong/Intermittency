module

public import AnomalousScaling.Frozen.Defs.latticePt
public import ScalarMultifractal.Thin.Block.Tiles
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.Geometry
import IntermittentField.Exponents.Dimension.Cells
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Points.Similarity.Neighbours

/-! # The enlarged cells (Theorem 3.14, Step 2)

Source: `sections/09-thin.tex`, proof of Theorem 3.14, Step 2: up to null sets `9Q` is the union of `9^d` cells of the
scale of `Q`, so the sum over the cells `Q` of `□_{-2}` of `(m(9Q)/|9Q|)^q`, `q ≤ 1`, is at most `9^d` times the sum over
the cells of `□_{-1}` of `(m(Q)/|Q|)^q`. As `9Q ⊆ □_{-1}`, no boundary layer has to be estimated. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField ScalarMultifractal.Thin.Block
open scoped ENNReal

namespace ScalarMultifractal.Thin.Rates

variable {d : ℕ}

/-- The cells of `A_*` of scale `-N`, `N ≥ 4`, have `9Q ⊆ □_{-1}`. -/
theorem nine_cell_subset {N : ℤ} (hN : 4 ≤ N) {y : Fin d → ℤ} (hy : y ∈ cellIndex d (-N) (-2)) :
    cube (latticePt (-N) y) (2 - N) ⊆ cube 0 (-1) := by
  have h1 : latticePt (-N) y ∈ cube (0 : Vec d) (-2) := ⟨_, hy, zero_add _⟩
  intro z hz
  rw [mem_cube_iff_norm_sub_lt] at h1 hz ⊢
  have h2 : (3 : ℝ) ^ (2 - N) ≤ 3 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 : z - 0 = (z - latticePt (-N) y) + (latticePt (-N) y - 0) := by abel
  rw [h3]
  refine (norm_add_le _ _).trans_lt ?_
  norm_num at h1 h2 ⊢
  linarith only [h1, h2, hz]

/-- The indices of the `9^d` cells of `9Q`, relative to `Q`. -/
private def shifts (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-4) 4

private theorem card_shifts : (shifts d).card = 9 ^ d := by simp [shifts]

/-- A point of `9Q` which lies in a cell lies in one of the `9^d` cells. -/
private theorem index_mem {n : ℤ} {z v : Fin d → ℤ} {x : Vec d} (hx : x ∈ cube (latticePt n z) (n + 2))
    (hv : x ∈ cube (latticePt n v) n) : v - z ∈ shifts d := by
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  rw [mem_cube_iff_norm_sub_lt] at hx hv
  rw [zpow_add₀ three_ne_zero] at hx
  refine Fintype.mem_piFinset.2 fun i ↦ ?_
  have h1 := (norm_le_pi_norm (x - latticePt n z) i).trans_lt hx
  have h2 := (norm_le_pi_norm (x - latticePt n v) i).trans_lt hv
  simp only [Pi.sub_apply, latticePt, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_lt] at h1 h2
  have h4 : (3 : ℝ) ^ n * ((v i : ℝ) - z i) < 3 ^ n * 5 := by linarith only [h1.2, h2.1]
  have h5 : (3 : ℝ) ^ n * (-5) < 3 ^ n * ((v i : ℝ) - z i) := by linarith only [h1.1, h2.2]
  have h6 : v i - z i < 5 := by exact_mod_cast lt_of_mul_lt_mul_left h4 h3.le
  have h7 : -5 < v i - z i := by exact_mod_cast lt_of_mul_lt_mul_left h5 h3.le
  rw [Pi.sub_apply, Finset.mem_Icc]
  omega

/-- The density of `9Q` against those of its cells. -/
private theorem density_enlarged_le {m : Measure (Vec d)}
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (n : ℤ) (z : Fin d → ℤ) :
    (m (cube (latticePt n z) (n + 2)) / volume (cube (latticePt n z) (n + 2))) ^ q ≤
      ∑ w ∈ shifts d, (m (cube (latticePt n (z + w)) n) / volume (cube (latticePt n (z + w)) n)) ^ q := by
  have h1 : m (cube (latticePt n z) (n + 2)) ≤ ∑ w ∈ shifts d, m (cube (latticePt n (z + w)) n) := by
    refine le_trans (measure_mono_ae ?_) (measure_biUnion_finset_le _ _)
    filter_upwards [Cells.ae_exists_mem_cube hfr] with x hx hx9
    obtain ⟨v, hv⟩ := hx n
    exact Set.mem_iUnion₂.2 ⟨v - z, index_mem hx9 hv, by rwa [add_sub_cancel]⟩
  have hvol (w : Fin d → ℤ) : volume (cube (latticePt n (z + w)) n) ≤ volume (cube (latticePt n z) (n + 2)) := by
    rw [← ENNReal.toReal_le_toReal (TwoLevel.chain_volume_cube_ne_top _ _) (TwoLevel.chain_volume_cube_ne_top _ _),
      TwoLevel.chain_volume_cube, TwoLevel.chain_volume_cube]
    gcongr
    · norm_num
    · omega
  refine le_trans (ENNReal.rpow_le_rpow ?_ hq.le) (Points.rpow_sum_le _ _ hq hq1)
  refine (ENNReal.div_le_div_right h1 _).trans ?_
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ ↦ ENNReal.div_le_div_left (hvol w) _

/-- **The enlarged cells.** -/
theorem sum_enlarged_le {m : Measure (Vec d)}
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    {N : ℕ} (hN : 4 ≤ N) :
    ∑ y ∈ cellFin d (-(N : ℤ)) (-2), (m (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ))) /
        volume (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ)))) ^ q ≤
      9 ^ d * ∑ y ∈ cellFin d (-(N : ℤ)) (-1), (m (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) /
        volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ q := by
  classical
  set f : (Fin d → ℤ) → ℝ≥0∞ := fun y ↦ (m (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) /
    volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ q with hf
  have h1 : ∀ w ∈ shifts d, ∑ y ∈ cellFin d (-(N : ℤ)) (-2), f (y + w) ≤ ∑ y ∈ cellFin d (-(N : ℤ)) (-1), f y := by
    intro w hw
    rw [← Finset.sum_image (f := f) (g := fun y ↦ y + w) fun a _ b _ h ↦ add_right_cancel h]
    refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun y hy ↦ mem_cellFin.2 ?_)
    have h2 : latticePt (-(N : ℤ)) (y + w) ∈ cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ)) := by
      rw [mem_cube_iff_norm_sub_lt, pi_norm_lt_iff (by positivity)]
      intro i
      have h3 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hw i)
      have h4 : |(w i : ℝ)| ≤ 4 := abs_le.2 ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
      have h5 : (0 : ℝ) < 3 ^ (-(N : ℤ)) := by positivity
      have h6 : (latticePt (-(N : ℤ)) (y + w) - latticePt (-(N : ℤ)) y) i = 3 ^ (-(N : ℤ)) * (w i : ℝ) := by
        simp only [latticePt, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        push_cast
        ring
      rw [h6, Real.norm_eq_abs, abs_mul, abs_of_pos h5, sub_eq_add_neg, zpow_add₀ three_ne_zero]
      have h7 := mul_le_mul_of_nonneg_left h4 h5.le
      rw [show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num]
      linarith only [h7, h5]
    obtain ⟨v, hv, hve⟩ := nine_cell_subset (by omega) (mem_cellFin.1 hy) h2
    have h8 : v = latticePt (-(N : ℤ)) (y + w) := (zero_add v).symm.trans hve
    rw [h8] at hv
    exact hv
  calc _ ≤ ∑ y ∈ cellFin d (-(N : ℤ)) (-2), ∑ w ∈ shifts d, f (y + w) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have := density_enlarged_le hfr hq hq1 (-(N : ℤ)) y
        rwa [show -(N : ℤ) + 2 = 2 - (N : ℤ) by ring] at this
    _ = ∑ w ∈ shifts d, ∑ y ∈ cellFin d (-(N : ℤ)) (-2), f (y + w) := Finset.sum_comm
    _ ≤ ∑ w ∈ shifts d, ∑ y ∈ cellFin d (-(N : ℤ)) (-1), f y := Finset.sum_le_sum h1
    _ = _ := by rw [Finset.sum_const, card_shifts, nsmul_eq_mul]; push_cast; rfl

end ScalarMultifractal.Thin.Rates
