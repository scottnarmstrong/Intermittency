module

public import AnomalousScaling.Frozen.Defs.matInner
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import AnomalousScaling.Proof.Recurrence.Vector
import Mathlib.Analysis.CStarAlgebra.Matrix
import AnomalousScaling.Fresh.Vector.Moments

/-! # Matrix pairings in the recurrence

The test matrix for decoupling is a rank-one matrix. Its operator norm gives
the two bounds required in Theorem 3.18.
-/

@[expose] public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace AnomalousScaling.Proof

variable {d : ℕ}

theorem matrixOperatorNorm_matTranspose (A : Mat d) :
    matrixOperatorNorm (matTranspose A) = matrixOperatorNorm A := by
  rw [matrixOperatorNorm_eq_l2_opNorm, matrixOperatorNorm_eq_l2_opNorm,
    show matTranspose A = Matrix.conjTranspose A by ext i j; rfl, Matrix.l2_opNorm_conjTranspose]

theorem matrixOperatorNorm_le_exp_sub_one [NeZero d] (A : Mat d) :
    matrixOperatorNorm A ≤ Real.exp (matrixOperatorNorm (A - 1)) := by
  have h := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub A (1 : Mat d)
  rw [matrixOperatorNorm_one] at h
  rw [add_comm] at h
  exact h.trans (Real.add_one_le_exp _)

theorem matrixOperatorNorm_vecMulVec_le (x y : Vec d) :
    matrixOperatorNorm (Matrix.vecMulVec x y) ≤ vecNorm x * vecNorm y := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
    (fun z ↦ ?_)
  rw [← WithLp.toLp_ofLp 2 z, Matrix.toEuclideanCLM_toLp]
  change vecNorm (matVecMul (Matrix.vecMulVec x y) z.ofLp) ≤ vecNorm x * vecNorm y * vecNorm z.ofLp
  have h : matVecMul (Matrix.vecMulVec x y) z.ofLp = vecDot y z.ofLp • x := by
    funext i
    simp only [matVecMul, Matrix.vecMulVec_apply, vecDot,
      Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_assoc]
    ring
  rw [h, show vecNorm (vecDot y z.ofLp • x) = |vecDot y z.ofLp| * vecNorm x by
    exact norm_smul (vecDot y z.ofLp) (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))]
  calc
    _ ≤ (vecNorm y * vecNorm z.ofLp) * vecNorm x :=
      mul_le_mul_of_nonneg_right (abs_vecDot_le_vecNorm_mul_vecNorm y z.ofLp) (vecNorm_nonneg _)
    _ = _ := by ring

/-- The state-dependent test matrix used in Step 5 of Proposition 4.1. -/
noncomputable def recurrenceTest (p : ℝ) (x : Vec d) (A : Mat d) : Mat d :=
  Matrix.vecMulVec x ((recurrenceVectorPower p
    (WithLp.toLp 2 (matVecMul (matTranspose A) x) : EuclideanSpace ℝ (Fin d))).ofLp)

theorem recurrenceTest_norm_le [NeZero d] {p : ℝ} (hp : 2 ≤ p) (x : Vec d) (A : Mat d) :
    matrixOperatorNorm (recurrenceTest p x A) ≤
      Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) * vecNorm x ^ p := by
  have h := matrixOperatorNorm_vecMulVec_le x ((recurrenceVectorPower p
    (WithLp.toLp 2 (matVecMul (matTranspose A) x) : EuclideanSpace ℝ (Fin d))).ofLp)
  change matrixOperatorNorm (recurrenceTest p x A) ≤ vecNorm x * ‖recurrenceVectorPower p
    (WithLp.toLp 2 (matVecMul (matTranspose A) x) : EuclideanSpace ℝ (Fin d))‖ at h
  rw [norm_recurrenceVectorPower hp] at h
  refine h.trans ?_
  have hAx := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose A) x
  rw [matrixOperatorNorm_matTranspose] at hAx
  have hAx' := hAx.trans (mul_le_mul_of_nonneg_right (matrixOperatorNorm_le_exp_sub_one A)
    (vecNorm_nonneg x))
  calc
    _ ≤ vecNorm x * (Real.exp (matrixOperatorNorm (A - 1)) * vecNorm x) ^ (p - 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (vecNorm_nonneg _) hAx' (by linarith)) (vecNorm_nonneg _)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (vecNorm_nonneg _), ← Real.exp_mul, mul_comm _ (p - 1),
        mul_left_comm, mul_comm (vecNorm x) (vecNorm x ^ (p - 1)), ← Real.rpow_add_one' (vecNorm_nonneg _) (by linarith),
        sub_add_cancel]

theorem recurrenceTest_sub_norm_le [NeZero d] {p : ℝ} (hp : 2 ≤ p) (x : Vec d) (A A' : Mat d) :
    matrixOperatorNorm (recurrenceTest p x A - recurrenceTest p x A') ≤
      (p - 1) * Real.exp ((p - 2) * (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
        matrixOperatorNorm (A - A') * vecNorm x ^ p := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (matVecMul (matTranspose A) x)
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (matVecMul (matTranspose A') x)
  have he : recurrenceTest p x A - recurrenceTest p x A' =
      Matrix.vecMulVec x (recurrenceVectorPower p u - recurrenceVectorPower p v).ofLp := by
    ext i j
    simp only [recurrenceTest, u, v, Matrix.sub_apply, Matrix.vecMulVec_apply,
      PiLp.sub_apply, mul_sub]
  rw [he]
  refine (matrixOperatorNorm_vecMulVec_le x _).trans ?_
  change vecNorm x * ‖recurrenceVectorPower p u - recurrenceVectorPower p v‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_recurrenceVectorPower_sub_le hp u v)
    (vecNorm_nonneg x)).trans ?_
  let K := matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A')
  have hK : matrixOperatorNorm (A - 1) ≤ K :=
    le_add_of_nonneg_right (matrixOperatorNorm_nonneg _)
  have hK' : matrixOperatorNorm (A' - 1) ≤ K := by
    have h := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (A' - 1) (A - 1)
    rw [show A' - 1 - (A - 1) = -(A - A') by abel,
      matrixOperatorNorm_eq_l2_opNorm (- (A - A')), norm_neg, ← matrixOperatorNorm_eq_l2_opNorm] at h
    exact h
  have hR : max ‖u‖ ‖v‖ ≤ Real.exp K * vecNorm x := by
    have hb (B : Mat d) (hB : matrixOperatorNorm (B - 1) ≤ K) :
        vecNorm (matVecMul (matTranspose B) x) ≤ Real.exp K * vecNorm x := by
      refine (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans ?_
      rw [matrixOperatorNorm_matTranspose]
      exact mul_le_mul_of_nonneg_right ((matrixOperatorNorm_le_exp_sub_one B).trans
        (Real.exp_le_exp.mpr hB)) (vecNorm_nonneg x)
    exact max_le (hb A hK) (hb A' hK')
  have hdiff : ‖u - v‖ ≤ matrixOperatorNorm (A - A') * vecNorm x := by
    have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose (A - A')) x
    rw [matrixOperatorNorm_matTranspose] at h
    have hh : matVecMul (matTranspose (A - A')) x =
        matVecMul (matTranspose A) x - matVecMul (matTranspose A') x := by
      funext i
      simp only [matVecMul, matTranspose, Matrix.transpose_apply, Pi.sub_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hh] at h
    exact h
  have hx0 := vecNorm_nonneg x
  have hp1 : 0 ≤ p - 1 := by linarith
  have hp2 := sub_nonneg.mpr hp
  calc
    _ ≤ vecNorm x * ((p - 1) * (Real.exp K * vecNorm x) ^ (p - 2) *
        (matrixOperatorNorm (A - A') * vecNorm x)) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (vecNorm_nonneg x), ← Real.exp_mul,
        mul_comm K, show vecNorm x ^ p = vecNorm x ^ (p - 2) * vecNorm x ^ (2 : ℝ) by
          rw [← Real.rpow_add_of_nonneg (vecNorm_nonneg _) hp2 (by norm_num), sub_add_cancel],
        Real.rpow_two]
      ring

/-- Pairing a rank-one matrix with a slope gives the corresponding vector observation. -/
theorem matInner_vecMulVec (x y : Vec d) (B : Mat d) :
    matInner (Matrix.vecMulVec x y) B = vecDot y (matVecMul (matTranspose B) x) := by
  simp only [matInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, matTranspose, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, vecDot, matVecMul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem recurrence_abs_matInner_le (A B : Mat d) :
    |matInner A B| ≤ (d : ℝ) * matrixOperatorNorm A * matrixOperatorNorm B := by
  let C := matTranspose A * B
  have hC : matrixOperatorNorm C ≤ matrixOperatorNorm A * matrixOperatorNorm B := by
    simpa only [matrixOperatorNorm_matTranspose] using matrixOperatorNorm_mul_le (matTranspose A) B
  change |Matrix.trace C| ≤ _
  rw [Matrix.trace]
  calc
    _ ≤ ∑ i : Fin d, |C i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, matrixOperatorNorm A * matrixOperatorNorm B :=
      Finset.sum_le_sum fun i _ ↦ (abs_entry_le_matrixOperatorNorm C i i).trans hC
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem continuous_recurrenceTest {p : ℝ} (hp : 2 ≤ p) :
    Continuous (fun z : Vec d × Mat d ↦ recurrenceTest p z.1 z.2) := by
  have hAx : Continuous (fun z : Vec d × Mat d ↦ matVecMul (matTranspose z.2) z.1) := by
    unfold matVecMul matTranspose
    fun_prop
  have hv := (AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.comp hAx).rpow_const
    (fun _ ↦ Or.inr (sub_nonneg.mpr hp))
  have he : (fun z : Vec d × Mat d ↦ recurrenceTest p z.1 z.2) =
      fun z ↦ Matrix.vecMulVec z.1
        (vecNorm (matVecMul (matTranspose z.2) z.1) ^ (p - 2) • matVecMul (matTranspose z.2) z.1) := rfl
  rw [he]
  refine continuous_matrix fun i j ↦ ?_
  simp only [Matrix.vecMulVec_apply]
  exact ((continuous_apply i).comp continuous_fst).mul ((continuous_apply j).comp (hv.smul hAx))

end AnomalousScaling.Proof
