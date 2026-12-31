module

public import MatrixChaos.Frozen.Defs.gridCube
public import MatrixChaos.Spectra.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MatrixChaos.Spectra.Addresses.TriadicMeasure
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.Tilt.CubeGeometry

/-! # The cubes of a grid (`12-spectra.tex:128`, `12-spectra.tex:139`, `12-spectra.tex:143`)

Elementary geometry of a cube `Q` and of its triple `3Q`, and the comparison of the total volume of
the cubes of a grid in a set with the volume of the set: the closed cubes share only faces. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ}

private theorem mem_tripleCube {a x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) :
    x ∈ tripleCube a r hr ↔ ∀ i, a i - r < x i ∧ x i < a i + 2 * r := by
  change dist (WithLp.ofLp x) (fun i => (a i - r) + 3 * r / 2) < 3 * r / 2 ↔ _
  rw [dist_pi_lt_iff (by positivity)]
  simp only [Real.dist_eq, abs_lt]
  refine forall_congr' fun i => ?_
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem measurableSet_badTriple (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    MeasurableSet (tripleCube a r hr) :=
  (Metric.isOpen_ball.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))).measurableSet

theorem volume_badTriple (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume (tripleCube a r hr) = ENNReal.ofReal ((3 * r) ^ d) := by
  rw [tripleCube, openCube, (PiLp.volume_preserving_ofLp _).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet, Real.volume_pi_ball _ (by positivity)]
  simp [show 2 * (3 * r / 2) = 3 * r by ring]

theorem badCell_subset_triple (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    closedCube a r hr ⊆ tripleCube a r hr := fun x hx =>
  (mem_tripleCube hr).2 fun i => by
    have := (mem_tiltCube hr).1 hx i
    constructor <;> linarith [this.1, this.2]

theorem badTriple_subset_closedCube (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    tripleCube a r hr ⊆
      closedCube (a - WithLp.toLp 2 fun _ : Fin d => r) (3 * r) (by positivity) :=
  preimage_mono Metric.ball_subset_closedBall

/-- The triple of `Q` is in the ball of radius `2 √d r` about every point of `Q`. -/
theorem badTriple_subset_ball (hd : 0 < d) {a x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ closedCube a r hr) : tripleCube a r hr ⊆ Metric.ball x (2 * √d * r) := by
  intro y hy
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rw [Metric.mem_ball, PiLp.dist_eq_of_L2, show 2 * √d * r = √(∑ _i : Fin d, (2 * r) ^ 2) by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
    ring]
  refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_)
  have h₁ := (mem_tiltCube hr).1 hx i
  have h₂ := (mem_tripleCube hr).1 hy i
  refine pow_lt_pow_left₀ ?_ dist_nonneg two_ne_zero
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The cubes of a grid in a set have at most the volume of the set. -/
theorem tsum_volume_gridCube_le (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (U : Set (EuclideanSpace ℝ (Fin d))) :
    ∑' k : Fin d → ℤ, {k | gridCube a r hr k ⊆ U}.indicator
      (fun k => volume (gridCube a r hr k)) k ≤ volume U := by
  rw [← tsum_subtype {k | gridCube a r hr k ⊆ U} fun k => volume (gridCube a r hr k),
    ← measure_iUnion₀ (f := fun k : {k | gridCube a r hr k ⊆ U} => gridCube a r hr k) ?_
      fun k => (measurableSet_tiltCube _ hr).nullMeasurableSet]
  · exact measure_mono (iUnion_subset fun k => k.2)
  rintro ⟨k, _⟩ ⟨l, _⟩ hkl
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
    by_contra! h
    exact hkl (Subtype.ext (funext h))
  refine measure_mono_null (t := {x | x i = a i + r * max (k i : ℝ) (l i)}) ?_
    (Addresses.volume_address_coordinate_face i _)
  rintro x ⟨hk, hl⟩
  have hk := (mem_tiltCube hr).1 hk i
  have hl := (mem_tiltCube hr).1 hl i
  simp only [PiLp.add_apply] at hk hl
  rw [mem_ofPred_eq]
  rcases lt_or_gt_of_ne hi with h | h
  · have h' : (k i : ℝ) + 1 ≤ l i := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h' hr.le
    rw [max_eq_right (by linarith)]
    linarith [hk.2, hl.1]
  · have h' : (l i : ℝ) + 1 ≤ k i := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h' hr.le
    rw [max_eq_left (by linarith)]
    linarith [hl.2, hk.1]

end MatrixChaos.Spectra
