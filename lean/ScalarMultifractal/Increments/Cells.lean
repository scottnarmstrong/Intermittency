module

public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Pullback.Measurable
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Dimension.Cells
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Oscillation.Window.Neighbours

/-!
# Oscillations on moving cubes and on cells

`sections/06-pressure.tex:176-178` (proof of Proposition 6.5(b)). `oscSum u p k n = ∑_I |I| (osc_I u)^p`, the sum over
the cells `I` of scale `n` of `□_k`. The integral of `(osc_{x+□_n} u)^p` over the points `x` with `x + □_n ⊆ □_k` is
at most a constant times `oscSum u p k n`, since each cell meets `x + □_n` for `x` in a set of volume at most
`3^d |I|`. The paper uses chains of cells joined through faces; here the bound of an oscillation by those of the
neighbouring cells is `Oscillation.Window.ediam_image_cube_le`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace ScalarMultifractal.Increments

variable {d : ℕ}

/-- `∑_I |I| (osc_I u)^p`, the sum over the cells `I` of scale `n` of `□_k`. -/
@[expose] noncomputable def oscSum (u : Vec d → ℝ) (p : ℝ) (k n : ℤ) : ℝ≥0∞ :=
  ∑ y ∈ (finite_cellIndex d n k).toFinset, volume (cube (latticePt n y) n) *
    Metric.ediam (u '' cube (latticePt n y) n) ^ p

/-- A cube contains the cubes whose centre is near its own centre. -/
theorem cube_subset_cube_of_norm {c c' : Vec d} {n m : ℤ} (h : ‖c - c'‖ + (3 : ℝ) ^ n / 2 ≤ (3 : ℝ) ^ m / 2) :
    cube c n ⊆ cube c' m := by
  rw [IntermittentField.Dimension.cube_eq_ball, IntermittentField.Dimension.cube_eq_ball]
  exact Metric.ball_subset_ball' (by rw [dist_eq_norm]; linarith only [h])

theorem volume_cube_eq (c c' : Vec d) (n : ℤ) : volume (cube c n) = volume (cube c' n) := by
  rw [Cells.volume_cube_eq_ofReal, Cells.volume_cube_eq_ofReal]

theorem volume_cube_succ (c c' : Vec d) (n : ℤ) : volume (cube c (n + 1)) = 3 ^ d * volume (cube c' n) := by
  rw [Cells.volume_cube_eq_ofReal, Cells.volume_cube_eq_ofReal, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  congr 2
  push_cast
  ring

theorem volume_cube_add (t : ℤ) (k : ℕ) :
    volume (cube (0 : Vec d) (t + k)) = (3 ^ d) ^ k * volume (cube (0 : Vec d) t) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ← add_assoc, volume_cube_succ _ 0, ih, pow_succ', mul_assoc]

/-- The constant of the comparison of moving cubes with cells. -/
@[expose] noncomputable def coverConst (d : ℕ) (p : ℝ) : ℝ≥0∞ := (2 ^ d) ^ (p - 1) * 3 ^ d

theorem coverConst_ne_top {p : ℝ} (hp : 1 ≤ p) : coverConst d p ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by finiteness)) (by finiteness)

/-- The oscillation on `x + □_n ⊆ □_k` and those of the cells of scale `n` whose enlargement contains `x`. -/
private theorem ediam_rpow_le {u : Vec d → ℝ} (hu : Continuous u) {p : ℝ} (hp : 1 ≤ p) {k n : ℤ} (hn : n ≤ k) {x : Vec d}
    (hx : cube x n ⊆ cube 0 k) :
    Metric.ediam (u '' cube x n) ^ p ≤ (2 ^ d) ^ (p - 1) * ∑ y ∈ (finite_cellIndex d n k).toFinset,
      (cube (latticePt n y) (n + 1)).indicator (fun _ ↦ Metric.ediam (u '' cube (latticePt n y) n) ^ p) x := by
  classical
  set F := (Oscillation.Window.finite_neighbours x n).1.toFinset with hF
  have hcard : (F.card : ℝ≥0∞) ≤ 2 ^ d := by
    have h := (Oscillation.Window.finite_neighbours x n).2
    rw [Set.ncard_eq_toFinset_card _ (Oscillation.Window.finite_neighbours x n).1] at h
    exact_mod_cast h
  have h0 : latticePt k (0 : Fin d → ℤ) = 0 := by ext; simp [latticePt]
  refine (ENNReal.rpow_le_rpow (Oscillation.Window.ediam_image_cube_le hu.continuousOn) (zero_le_one.trans hp)).trans
    ((ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hp).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow hcard (by linarith only [hp])) ?_))
  have hmem : ∀ v ∈ F, v ∈ (finite_cellIndex d n k).toFinset ∧ x ∈ cube (latticePt n v) (n + 1) := by
    intro v hv
    obtain ⟨z, hzv, hzx⟩ := (Set.Finite.mem_toFinset _).1 hv
    constructor
    · have h := Cells.cube_subset_of_mem hn (w := 0) (by rw [h0]; exact hx hzx) hzv (Cells.latticePt_mem_cube n v)
      rw [h0, ← zero_add (latticePt n v)] at h
      exact (Set.Finite.mem_toFinset _).2 (TwoLevel.two_window_grid_centre_mem_iff.1 h)
    · rw [IntermittentField.Dimension.cube_eq_ball, Metric.mem_ball] at hzv hzx ⊢
      have h3 : (3 : ℝ) ^ (n + 1) = 3 ^ n * 3 := zpow_add_one₀ (by norm_num) n
      have := dist_triangle_left x (latticePt n v) z
      have h3' : (0 : ℝ) < 3 ^ n := by positivity
      linarith
  calc ∑ v ∈ F, Metric.ediam (u '' cube (latticePt n v) n) ^ p
      = ∑ v ∈ F, (cube (latticePt n v) (n + 1)).indicator
          (fun _ ↦ Metric.ediam (u '' cube (latticePt n v) n) ^ p) x :=
        Finset.sum_congr rfl fun v hv ↦ by rw [Set.indicator_of_mem (hmem v hv).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset fun v hv ↦ (hmem v hv).1

/-- **Moving cubes and cells**: `∫_E (osc_{x+□_n} u)^p dx ≤ C ∑_I |I| (osc_I u)^p` if `x + □_n ⊆ □_k` for `x ∈ E`. -/
theorem lintegral_ediam_rpow_le {u : Vec d → ℝ} (hu : Continuous u) {p : ℝ} (hp : 1 ≤ p) {k n : ℤ} (hn : n ≤ k)
    {E : Set (Vec d)} (hE : MeasurableSet E) (hx : ∀ x ∈ E, cube x n ⊆ cube 0 k) :
    ∫⁻ x in E, Metric.ediam (u '' cube x n) ^ p ≤ coverConst d p * oscSum u p k n := by
  have hm (y : Fin d → ℤ) : Measurable ((cube (latticePt n y) (n + 1)).indicator
      fun _ ↦ Metric.ediam (u '' cube (latticePt n y) n) ^ p) :=
    measurable_const.indicator (measurableSet_cube _ _)
  calc _ ≤ ∫⁻ x in E, (2 ^ d) ^ (p - 1) * ∑ y ∈ (finite_cellIndex d n k).toFinset, (cube (latticePt n y) (n + 1)).indicator
          (fun _ ↦ Metric.ediam (u '' cube (latticePt n y) n) ^ p) x :=
        setLIntegral_mono' hE fun x h ↦ ediam_rpow_le hu hp hn (hx x h)
    _ ≤ ∫⁻ x, (2 ^ d) ^ (p - 1) * ∑ y ∈ (finite_cellIndex d n k).toFinset, (cube (latticePt n y) (n + 1)).indicator
          (fun _ ↦ Metric.ediam (u '' cube (latticePt n y) n) ^ p) x := setLIntegral_le_lintegral _ _
    _ = coverConst d p * oscSum u p k n := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun y _ ↦ hm y), lintegral_finsetSum _ fun y _ ↦ hm y,
          coverConst, oscSum, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [lintegral_indicator_const (measurableSet_cube _ _), volume_cube_succ _ (latticePt n y)]
        ring

/-- A sum over cells `I_y` of scale `n`, weighted by their volumes, is an integral over their union. -/
theorem sum_volume_mul_le_lintegral {n : ℤ} (S : Finset (Fin d → ℤ)) (X : (Fin d → ℤ) → ℝ≥0∞) (f : Vec d → ℝ≥0∞)
    (h : ∀ y ∈ S, ∀ x ∈ cube (latticePt n y) n, X y ≤ f x) :
    ∑ y ∈ S, volume (cube (latticePt n y) n) * X y ≤ ∫⁻ x in ⋃ y ∈ S, cube (latticePt n y) n, f x := by
  have hd : Set.PairwiseDisjoint (S : Set (Fin d → ℤ)) fun y ↦ cube (latticePt n y) n := fun y _ y' _ hne ↦
    Set.disjoint_left.2 fun x hx hx' ↦ hne (Cells.index_eq_of_mem_closure (subset_closure hx) hx')
  rw [lintegral_biUnion_finset hd fun y _ ↦ measurableSet_cube _ _]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  rw [mul_comm, ← setLIntegral_const]
  exact setLIntegral_mono' (measurableSet_cube _ _) (h y hy)

/-- For a point `x` of the cell `I` of scale `n ≤ s` with centre `c`: `c + □_s ⊆ x + □_{s+1} ⊆ c + □_{s+2}`. -/
theorem cube_subset_of_mem_cell {c x : Vec d} {n s : ℤ} (hs : n ≤ s) (hx : x ∈ cube c n) :
    cube c s ⊆ cube x (s + 1) ∧ cube x (s + 1) ⊆ cube c (s + 2) := by
  have h1 : (3 : ℝ) ^ n ≤ 3 ^ s := zpow_le_zpow_right₀ (by norm_num) hs
  have h2 : (3 : ℝ) ^ (s + 1) = 3 ^ s * 3 := zpow_add_one₀ (by norm_num) s
  have h3 : (3 : ℝ) ^ (s + 2) = 3 ^ s * 9 := by rw [zpow_add₀ (by norm_num)]; norm_num
  have h4 : (0 : ℝ) < 3 ^ s := by positivity
  rw [IntermittentField.Dimension.cube_eq_ball, mem_ball_iff_norm] at hx
  exact ⟨cube_subset_cube_of_norm (by rw [norm_sub_rev]; linarith), cube_subset_cube_of_norm (by linarith)⟩

/-- **Enlarged cells and cells**: `∑_y |I_y| (osc_{c_y+□_s} u)^p ≤ C ∑_I |I| (osc_I u)^p`, for cells `I_y` of scale `n ≤ s` and
the cells `I` of scale `s + 1`. -/
theorem sum_ediam_enlarged_le {u : Vec d → ℝ} (hu : Continuous u) {p : ℝ} (hp : 1 ≤ p) {k n s : ℤ} (hs : n ≤ s)
    (hk : s + 1 ≤ k) (S : Finset (Fin d → ℤ)) (hS : ∀ y ∈ S, cube (latticePt n y) (s + 2) ⊆ cube 0 k) :
    ∑ y ∈ S, volume (cube (latticePt n y) n) * Metric.ediam (u '' cube (latticePt n y) s) ^ p ≤
      coverConst d p * oscSum u p k (s + 1) := by
  refine (sum_volume_mul_le_lintegral S _ (fun x ↦ Metric.ediam (u '' cube x (s + 1)) ^ p) fun y _ x hx ↦ ?_).trans
    (lintegral_ediam_rpow_le hu hp hk (S.measurableSet_biUnion fun y _ ↦ measurableSet_cube _ _) fun x hx ↦ ?_)
  · exact ENNReal.rpow_le_rpow (Metric.ediam_mono (Set.image_mono (cube_subset_of_mem_cell hs hx).1)) (zero_le_one.trans hp)
  · obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.1 hx
    exact (cube_subset_of_mem_cell hs hx).2.trans (hS y hy)

end ScalarMultifractal.Increments
