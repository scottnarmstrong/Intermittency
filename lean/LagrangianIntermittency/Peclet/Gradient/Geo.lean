module

public import AnomalousScaling.Exports.LagrangianP2Reg
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# Geometry of the unit cube `□_1` and its Hölder fields (Lemma 5.1)

Euclidean balls of radius `≤ 1` centred in `□_0` lie in `□_1 = cube 0 1`; points of `□_1` have
Euclidean norm `≤ 3√d/2`; a matrix field with a Hölder bound on a set is continuous there, hence
measurable after extension by `0`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `|y i| ≤ ‖y‖_∞`-type bound: a point of `□_l` has all coordinates below `3^l/2`. -/
theorem ligrad_abs_lt_of_mem_cube {y : Vec d} {l : ℤ} (hy : y ∈ cube (0 : Vec d) l) (i : Fin d) :
    |y i| < (3 : ℝ) ^ l / 2 := by
  have := mem_cube_iff_norm_sub_lt.1 hy
  rw [sub_zero] at this
  exact (norm_le_pi_norm y i).trans_lt (by simpa using this) |> fun h ↦ by simpa using h

/-- Euclidean balls of radius `t ∈ [0, 1]` about points of `□_0` lie in `□_1`. -/
theorem ligrad_ball_subset_cube [NeZero d] {x₀ : Vec d} (hx₀ : x₀ ∈ cube (0 : Vec d) 0) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ 1) : euclideanBall x₀ t ⊆ cube (0 : Vec d) 1 := by
  intro y hy
  rw [mem_cube_iff_norm_sub_lt, sub_zero]
  refine (pi_norm_lt_iff (by norm_num)).2 fun i ↦ ?_
  have hy' : euclideanSqDist y x₀ < t ^ 2 := hy
  have h1 : (y i - x₀ i) ^ 2 < 1 :=
    (sq_coord_sub_le_euclideanSqDist y x₀ i).trans_lt (hy'.trans_le (by nlinarith))
  have h2 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h1)
  have h3 := abs_lt.1 (ligrad_abs_lt_of_mem_cube hx₀ i)
  rw [Real.norm_eq_abs, abs_lt]
  norm_num at h3 ⊢
  constructor <;> linarith

/-- Points of `□_1` have Euclidean norm at most `3√d/2`. -/
theorem ligrad_vecNorm_le_of_mem_cube {y : Vec d} (hy : y ∈ cube (0 : Vec d) 1) :
    vecNorm y ≤ 3 / 2 * Real.sqrt d := by
  have hi : ∀ i, y i * y i ≤ (3 / 2) ^ 2 := fun i ↦ by
    have := abs_lt.1 (ligrad_abs_lt_of_mem_cube hy i)
    norm_num at this
    nlinarith [this.1, this.2]
  rw [show 3 / 2 * Real.sqrt d = Real.sqrt ((3 / 2) ^ 2 * d) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
  refine Real.le_sqrt_of_sq_le ?_
  rw [vecNorm_sq_eq_vecNormSq]
  simp only [vecNormSq, vecDot]
  calc ∑ i, y i * y i ≤ ∑ _i : Fin d, (3 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hi i
    _ = _ := by simp [mul_comm]

/-- An entry of a matrix is at most its operator norm. -/
theorem ligrad_abs_entry_le [NeZero d] (A : Mat d) (i j : Fin d) : |A i j| ≤ matrixOperatorNorm A := by
  have h1 : vecNorm (basisVec j) = 1 := by
    have h := vecNorm_sq_eq_vecNormSq (basisVec j)
    have : vecNormSq (basisVec j) = 1 := by
      simp [vecNormSq, vecDot, basisVec, Pi.single_apply]
    nlinarith [vecNorm_nonneg (basisVec j)]
  have h2 := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm A (basisVec j)
  have h3 : matVecMul A (basisVec j) i = A i j := by
    simp [matVecMul, basisVec, Pi.single_apply]
  rw [h1, mul_one] at h2
  exact h3 ▸ (compare_abs_le_vecNorm _ i).trans h2

/-- A matrix field with `‖b x - b y‖ ≤ θ |x - y|^α` on `S` (`α > 0`) is continuous on `S`. -/
theorem ligrad_continuousOn [NeZero d] {S : Set (Vec d)} {b : Vec d → Mat d} {θ α : ℝ} (hα : 0 < α)
    (hH : ∀ x ∈ S, ∀ y ∈ S, matrixOperatorNorm (b x - b y) ≤ θ * vecNorm (x - y) ^ α) :
    ContinuousOn b S := by
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ fun x hx ↦ ?_
  have hcont : Continuous fun y : Vec d ↦ θ * vecNorm (y - x) ^ α := by
    have : Continuous fun y : Vec d ↦ vecNorm (y - x) :=
      ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp (continuous_id.sub continuous_const)).norm
    exact continuous_const.mul (this.rpow_const fun _ ↦ Or.inr hα.le)
  have h0 : Tendsto (fun y : Vec d ↦ θ * vecNorm (y - x) ^ α) (𝓝[S] x) (𝓝 0) := by
    have := (hcont.tendsto x).mono_left (nhdsWithin_le_nhds (s := S))
    simpa [vecNorm, hα.ne'] using this
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_) h0)
  rw [Real.dist_eq]
  exact (ligrad_abs_entry_le (b y - b x) i j).trans' (by simp) |>.trans (hH y hy x hx)

end LagrangianIntermittency
