module

public import QuenchedIntermittency.Flat.Analytic.Step1.Data
public import AnomalousScaling.Frozen.Defs.cube
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import SpontaneousStochasticity.Holdercut.Finite
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Compare.FaceGeometry
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import IntermittentField.Inviscid.Measure.Total

/-! # The unit cube `D` and the Euclidean distance (`07-flat.tex`, Step 1)

`D = cube 0 0` is the sup-norm ball of radius `1/2`, so `closure D = D̄ = qiholder_Dbar d`; it is
also `openCube 0 (3 ^ 0)` of SS. The Euclidean distance is comparable with the sup distance, and every
point of `D̄` is within Euclidean distance `1` of `∂D`. -/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

theorem qiflatS1_closure_cube [NeZero d] :
    closure (cube (0 : Vec d) 0) = Metric.closedBall (0 : Vec d) (1 / 2) := by
  rw [IntermittentField.ivmeasA_cube_zero, closure_ball _ (by norm_num)]

theorem qiflatS1_cube_eq_openCube :
    cube (0 : Vec d) 0 = SpontaneousStochasticity.openCube 0 ((3 : ℝ) ^ (0 : ℤ)) := by
  rw [SpontaneousStochasticity.ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube,
    translateSet_zero, cube_zero_eq]

private theorem qiflatS1_vecNormSq_eq (v : Vec d) : vecNormSq v = ∑ i, v i ^ 2 := by
  simp [vecNormSq, vecDot, sq]

theorem qiflatS1_dist_le_euclideanDist (x z : Vec d) : dist x z ≤ euclideanDist x z := by
  rw [dist_pi_le_iff (euclideanDist_nonneg x z)]
  intro i
  rw [Real.dist_eq]
  refine Real.abs_le_sqrt ?_
  rw [qiflatS1_vecNormSq_eq]
  simpa using Finset.single_le_sum (f := fun j ↦ (x - z) j ^ 2) (fun j _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

theorem qiflatS1_euclideanDist_le (x z : Vec d) : euclideanDist x z ≤ d * dist x z := by
  unfold euclideanDist euclideanNorm
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [qiflatS1_vecNormSq_eq]
  have h : ∀ i, (x - z) i ^ 2 ≤ dist x z ^ 2 := fun i ↦ by
    have := dist_le_pi_dist x z i
    rw [Real.dist_eq] at this
    simpa using sq_le_sq' (by linarith [abs_nonneg (x i - z i), neg_abs_le (x i - z i)]) 
      ((le_abs_self _).trans this)
  calc ∑ i, (x - z) i ^ 2 ≤ ∑ _i : Fin d, dist x z ^ 2 := Finset.sum_le_sum fun i _ ↦ h i
    _ = d * dist x z ^ 2 := by simp
    _ ≤ (d * dist x z) ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (d : ℝ) ≤ d ^ 2 := by
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · simp
          · nlinarith [(Nat.one_le_cast.2 hd : (1 : ℝ) ≤ d)]
        exact this

/-- Every point of `D̄` is within Euclidean distance `1` of a point of `∂D`. -/
theorem qiflatS1_exists_boundary [NeZero d] {x : Vec d} (hx : x ∈ closure (cube (0 : Vec d) 0)) :
    ∃ b ∈ closure (cube (0 : Vec d) 0) \ cube (0 : Vec d) 0, euclideanDist x b ≤ 1 := by
  rw [qiflatS1_closure_cube, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)] at hx
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hi := abs_le.1 (by simpa only [Real.norm_eq_abs] using hx i₀)
  refine ⟨Function.update x i₀ (1 / 2), ⟨?_, ?_⟩, ?_⟩
  · rw [qiflatS1_closure_cube, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    rw [Real.norm_eq_abs, abs_le]
    by_cases hj : j = i₀
    · subst hj; simp only [Function.update_self]; constructor <;> linarith
    · simp only [Function.update_of_ne hj]
      exact abs_le.1 (by simpa only [Real.norm_eq_abs] using hx j)
  · rw [IntermittentField.ivmeasA_cube_zero, Metric.mem_ball, dist_zero_right, not_lt]
    refine le_trans ?_ (norm_le_pi_norm _ i₀)
    simp
  · unfold euclideanDist euclideanNorm
    rw [Real.sqrt_le_one, qiflatS1_vecNormSq_eq,
      Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Function.update_of_ne hj]) (by simp)]
    simp only [Pi.sub_apply, Function.update_self]
    nlinarith [hi.1, hi.2]

end QuenchedIntermittency.Flat
