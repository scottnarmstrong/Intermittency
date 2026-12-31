module

public import MatrixChaos.Frozen.Defs.closedCube
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Elementary geometry of the closed cubes in the inverse moments of the tilt measures. -/

public section

open Set

namespace MatrixChaos.Spectra

variable {d : ℕ}

/-- Coordinates of the points of a closed cube. -/
theorem mem_tiltCube {a x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) :
    x ∈ closedCube a r hr ↔ ∀ i, a i ≤ x i ∧ x i ≤ a i + r := by
  change dist (WithLp.ofLp x) (fun i => a i + r / 2) ≤ r / 2 ↔ _
  rw [dist_pi_le_iff (by positivity)]
  refine forall_congr' fun i => ?_
  rw [Real.dist_eq, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem tiltCube_subset_ball (a : EuclideanSpace ℝ (Fin d)) {r R : ℝ} (hr : 0 < r)
    (hR : √d * r < R) : closedCube a r hr ⊆ Metric.ball a R := by
  intro x hx
  refine Metric.mem_ball.2 (lt_of_le_of_lt ?_ hR)
  rw [PiLp.dist_eq_of_L2, ← Real.sqrt_sq hr.le, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i, dist (x i) (a i) ^ 2 ≤ ∑ _ : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ => by
      have h := (mem_tiltCube hr).1 hx i
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = d * r ^ 2 := by simp

theorem isBounded_tiltCube (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    Bornology.IsBounded (closedCube a r hr) :=
  Metric.isBounded_ball.subset (tiltCube_subset_ball a hr (lt_add_one _))

theorem measurableSet_tiltCube (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    MeasurableSet (closedCube a r hr) :=
  (Metric.isClosed_closedBall.preimage (PiLp.continuous_ofLp 2 _)).measurableSet

/-- The dilation by `e^n` of a cube. -/
theorem preimage_exp_neg_smul_tiltCube (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (s : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-s) • y) ⁻¹' closedCube a r hr =
      closedCube (Real.exp s • a) (Real.exp s * r) (mul_pos (Real.exp_pos s) hr) := by
  ext y
  rw [mem_preimage, mem_tiltCube, mem_tiltCube]
  refine forall_congr' fun i => ?_
  have hs := Real.exp_pos s
  simp only [PiLp.smul_apply, smul_eq_mul, ← mul_add]
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' hs, div_le_iff₀' hs]

/-- A translate of the unit cube inside the dilated cube. -/
theorem unitCube_subset_preimage (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (h : EuclideanSpace ℝ (Fin d)) (h0 : ∀ i, 0 ≤ h i)
    (h1 : ∀ i, h i + 1 ≤ Real.exp n * r) :
    closedCube (Real.exp (n : ℝ) • a + h) 1 one_pos ⊆
      (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-(n : ℝ)) • y) ⁻¹' closedCube a r hr := by
  intro x hx
  refine (mem_tiltCube hr).2 fun i => ?_
  have hxi := (mem_tiltCube one_pos).1 hx i
  have he : Real.exp (-(n : ℝ)) * Real.exp n = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-(n : ℝ))
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hxi ⊢
  have ha : a i = Real.exp (-(n : ℝ)) * (Real.exp n * a i) := by rw [← mul_assoc, he, one_mul]
  have hr' : r = Real.exp (-(n : ℝ)) * (Real.exp n * r) := by rw [← mul_assoc, he, one_mul]
  constructor
  · rw [ha]
    exact mul_le_mul_of_nonneg_left (by linarith [h0 i]) hp.le
  · rw [ha, hr', ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [h1 i]) hp.le

end MatrixChaos.Spectra
