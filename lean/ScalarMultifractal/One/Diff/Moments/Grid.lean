module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Pullback.Measurable
public import ScalarMultifractal.One.Diff.Moments.OscSplit
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Cells.Overlap

/-! # Sums over the cells of a cube and of its neighbourhoods (Section 14.2, Steps 2b, 2d, 2e)

Source: `sections/14b-one.tex:291-326`. Sums over the cells of scale `n` of the cube `c + □_k`; Jensen's
inequality between two depths; and the bound of the sums over the overlapping cubes `W_I = z_I + □_{s+2}`,
`I` a cell of scale `s` of `U = c + □_L`, by a multiple of the sum over `3U`, with the
constant `9^d` of the source. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open scoped ENNReal Pointwise

namespace ScalarMultifractal.One.Diff.Moments

variable {d : ℕ}

/-- The sum of `f` over the cells of scale `n` of the grid of `c + □_k`. -/
@[expose] noncomputable def gridSum (c : Vec d) (k n : ℤ) (f : Set (Vec d) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ y ∈ (finite_cellIndex d n k).toFinset, f (cube (c + latticePt n y) n)

private theorem cube_add (c w : Vec d) (n : ℤ) : cube (c + w) n = c +ᵥ cube w n := by
  simp only [cube, vadd_vadd]

/-- The cells of `c + □_k` are the cells of its cells of an intermediate scale. -/
theorem gridSum_nested (c : Vec d) {k j n : ℤ} (hj : j ≤ k) (hn : n ≤ j) (f : Set (Vec d) → ℝ≥0∞) :
    gridSum c k n f =
      ∑ y ∈ (finite_cellIndex d j k).toFinset, gridSum (c + latticePt j y) j n f := by
  have h := Cells.sum_cubeCells_nested (d := d) 0 hj hn fun Q ↦ f (c +ᵥ Q)
  simp only [Cells.sum_cubeCells, ← Cells.latticePt_add_latticePt hj] at h
  have h0 : latticePt k (0 : Fin d → ℤ) = 0 := by
    funext i
    simp [latticePt]
  simp only [h0, zero_add, ← cube_add, ← add_assoc] at h
  exact h

/-- The neighbourhood `W_I = z_I + □_{s+2}` of a cell of `U = c + □_L` lies in `3U`. -/
theorem cube_neighbour_subset {c : Vec d} {L s : ℤ} (hs : s + 2 ≤ L) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d s L) : cube (c + latticePt s y) (s + 2) ⊆ cube c (L + 1) := by
  intro x hx
  have h1 := mem_cube_iff_norm_sub_lt.1 hx
  have h2 := mem_cube_iff_norm_sub_lt.1 (TwoLevel.two_window_grid_centre_mem_iff (z := c).2 hy)
  rw [mem_cube_iff_norm_sub_lt, zpow_add_one₀ (by norm_num)]
  have h3 : (3 : ℝ) ^ (s + 2) ≤ (3 : ℝ) ^ L := zpow_le_zpow_right₀ (by norm_num) hs
  have h4 : ‖x - c‖ ≤ ‖x - (c + latticePt s y)‖ + ‖c + latticePt s y - c‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    rw [sub_add_sub_cancel]
  change ‖c + latticePt s y - c‖ < _ at h2
  have h5 : (0 : ℝ) < (3 : ℝ) ^ L := zpow_pos (by norm_num) _
  linarith

/-- **The overlap of the grids**: the sum over the cells `I` of `U` of the sums over the cells of `W_I` is
at most `9^d` times the sum over the cells of `3U`. -/
theorem sum_gridSum_neighbour_le (c : Vec d) {L s n : ℤ} (hs : s + 2 ≤ L) (hn : n ≤ s)
    (f : Set (Vec d) → ℝ≥0∞) :
    ∑ y ∈ (finite_cellIndex d s L).toFinset, gridSum (c + latticePt s y) (s + 2) n f ≤
      9 ^ d * gridSum c (L + 1) n f := by
  classical
  set T := (finite_cellIndex d s L).toFinset
  set S := (finite_cellIndex d n (L + 1)).toFinset
  let shift (y : Fin d → ℤ) : Fin d → ℤ := fun i ↦ (3 : ℤ) ^ (s - n).toNat * y i
  have e (y v : Fin d → ℤ) : c + latticePt s y + latticePt n v = c + latticePt n (shift y + v) := by
    rw [add_assoc, Cells.latticePt_add_latticePt hn]
  have h1 : ∀ y ∈ T, gridSum (c + latticePt s y) (s + 2) n f =
      ∑ w ∈ S, if c + latticePt n w ∈ cube (c + latticePt s y) (s + 2) then
        f (cube (c + latticePt n w) n) else 0 := by
    intro y hy
    rw [← Finset.sum_filter, gridSum]
    refine Finset.sum_bij (fun v _ ↦ shift y + v) ?_ (fun _ _ _ _ h ↦ add_left_cancel h) ?_ ?_
    · intro v hv
      have h2 := TwoLevel.two_window_grid_centre_mem_iff (z := c + latticePt s y).2
        ((Set.Finite.mem_toFinset _).1 hv)
      change c + latticePt s y + latticePt n v ∈ _ at h2
      rw [e] at h2
      refine Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ?_, h2⟩
      exact TwoLevel.two_window_grid_centre_mem_iff (z := c).1
        (cube_neighbour_subset hs ((Set.Finite.mem_toFinset _).1 hy) h2)
    · intro w hw
      obtain ⟨-, hw⟩ := Finset.mem_filter.1 hw
      have h2 : shift y + (w - shift y) = w := add_sub_cancel _ _
      refine ⟨w - shift y, (Set.Finite.mem_toFinset _).2 ?_, h2⟩
      refine TwoLevel.two_window_grid_centre_mem_iff (z := c + latticePt s y).1 ?_
      change c + latticePt s y + latticePt n (w - shift y) ∈ _
      rw [e, h2]
      exact hw
    · intro v _
      rw [e]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, gridSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul' ?_ le_rfl
  have h := Cells.card_filter_mem_cube_le c (c + latticePt n w) s 2 T
  norm_num at h
  exact_mod_cast h

/-- The masses of the cubes `W_I` add up to at most `9^d` times the mass of `3U`. -/
theorem sum_measure_neighbour_le (μ : Measure (Vec d)) (c : Vec d) {L s : ℤ} (hs : s + 2 ≤ L) :
    ∑ y ∈ (finite_cellIndex d s L).toFinset, μ (cube (c + latticePt s y) (s + 2)) ≤
      9 ^ d * μ (cube c (L + 1)) := by
  have h := Cells.sum_measure_cube_le μ c s 2 (finite_cellIndex d s L).toFinset
    (measurableSet_cube c (L + 1)) fun y hy ↦ cube_neighbour_subset hs ((Set.Finite.mem_toFinset _).1 hy)
  norm_num at h
  exact h

end ScalarMultifractal.One.Diff.Moments
