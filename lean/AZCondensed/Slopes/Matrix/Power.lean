module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Power-weighted rank-one matrices

The proof of the rank-one operator norm bound is adapted from
`AnomalousScaling/Proof/Recurrence/Matrix.lean`.
-/

public section

open Homogenization Homogenization.Book.Ch02
open scoped Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

variable {d : ℕ}

/-- The matrix `G(v) = |v|^(p-2) vvᵗ` in the signed first-order estimate. -/
@[expose] noncomputable def powerRankOne (p : ℝ) (v : Vec d) : Mat d :=
  vecNorm v ^ (p - 2) • Matrix.vecMulVec v v

private theorem opNorm_vecMulVec_le (x y : Vec d) :
    ‖Matrix.vecMulVec x y‖ ≤ vecNorm x * vecNorm y := by
  rw [← matrixOperatorNorm_eq_l2_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
    (fun z ↦ ?_)
  rw [← WithLp.toLp_ofLp 2 z, Matrix.toEuclideanCLM_toLp]
  change vecNorm (matVecMul (Matrix.vecMulVec x y) z.ofLp) ≤ vecNorm x * vecNorm y * vecNorm z.ofLp
  have he : matVecMul (Matrix.vecMulVec x y) z.ofLp = vecDot y z.ofLp • x := by
    funext i
    simp only [matVecMul, Matrix.vecMulVec_apply, vecDot, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, mul_assoc]
    ring
  rw [he, show vecNorm (vecDot y z.ofLp • x) = |vecDot y z.ofLp| * vecNorm x by
    exact norm_smul (vecDot y z.ofLp) (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))]
  calc
    _ ≤ (vecNorm y * vecNorm z.ofLp) * vecNorm x :=
      mul_le_mul_of_nonneg_right (abs_vecDot_le_vecNorm_mul_vecNorm y z.ofLp) (vecNorm_nonneg _)
    _ = _ := by ring

private theorem mul_rpow_sub_le {a b q : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hq : 0 ≤ q) :
    b * (a ^ q - b ^ q) ≤ q * a ^ q * (a - b) := by
  have ha := hb.trans hba
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := b) (b := a) (f := fun t : ℝ ↦ t ^ (q + 1))
    (f' := fun t ↦ (q + 1) * t ^ q) (C := (q + 1) * a ^ q)
    (fun t _ ↦ by
      simpa only [add_sub_cancel_right] using
        (Real.hasDerivAt_rpow_const (x := t) (p := q + 1) (Or.inr (by linarith))).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := hb.trans ht.1
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hb.trans ht.1) ht.2.le hq) (by linarith))
    a ⟨hba, le_rfl⟩
  rw [Real.norm_eq_abs, Real.rpow_add_one' ha (by linarith),
    Real.rpow_add_one' hb (by linarith)] at h
  have hh := (le_abs_self _).trans h
  linarith only [hh]

private theorem norm_powerRankOne_sub_le_of_le {p : ℝ} (hp : 2 ≤ p) (v w : Vec d)
    (hvw : vecNorm w ≤ vecNorm v) :
    ‖powerRankOne p v - powerRankOne p w‖ ≤ p * vecNorm v ^ (p - 1) * vecNorm (v - w) := by
  let a := vecNorm v
  let b := vecNorm w
  let q := p - 2
  let D := vecNorm (v - w)
  have ha : 0 ≤ a := vecNorm_nonneg _
  have hb : 0 ≤ b := vecNorm_nonneg _
  have hD : 0 ≤ D := vecNorm_nonneg _
  have hq : 0 ≤ q := sub_nonneg.mpr hp
  have hab : b ≤ a := hvw
  have hnorm : a - b ≤ D := by
    exact (le_abs_self _).trans (abs_norm_sub_norm_le
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 w))
  have hpow : b ^ q ≤ a ^ q := Real.rpow_le_rpow hb hab hq
  have hscalar : b * (a ^ q - b ^ q) ≤ q * a ^ q * D :=
    (mul_rpow_sub_le hb hab hq).trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have he : powerRankOne p v - powerRankOne p w =
      a ^ q • Matrix.vecMulVec v (v - w) +
      a ^ q • Matrix.vecMulVec (v - w) w +
      (a ^ q - b ^ q) • Matrix.vecMulVec w w := by
    ext i j
    simp only [powerRankOne, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Pi.sub_apply, a, b, q]
    ring
  rw [he]
  calc
    _ ≤ ‖a ^ q • Matrix.vecMulVec v (v - w)‖ +
          ‖a ^ q • Matrix.vecMulVec (v - w) w‖ +
          ‖(a ^ q - b ^ q) • Matrix.vecMulVec w w‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ a ^ q * (a * D) + a ^ q * (D * b) + (a ^ q - b ^ q) * (b * b) := by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ha q),
        Real.norm_of_nonneg (sub_nonneg.mpr hpow)]
      gcongr <;> apply opNorm_vecMulVec_le
    _ ≤ a ^ q * (a * D) + a ^ q * (D * b) + q * a ^ q * D * b := by
      rw [show (a ^ q - b ^ q) * (b * b) = b * (a ^ q - b ^ q) * b by ring]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hscalar hb)
    _ ≤ a ^ q * (a * D) + a ^ q * (D * a) + q * a ^ q * D * a := by gcongr
    _ = p * vecNorm v ^ (p - 1) * vecNorm (v - w) := by
      rw [show p - 1 = q + 1 by dsimp [q]; ring, Real.rpow_add_one' ha (by linarith)]
      change _ = p * (a ^ q * a) * D
      dsimp [q]
      ring

/-- Proposition 8.4 (G increment). The power-weighted rank-one matrix has the stated operator norm
increment bound. -/
theorem matrixOperatorNorm_powerRankOne_sub_le {p : ℝ} (hp : 2 ≤ p) (v w : Vec d) :
    matrixOperatorNorm (powerRankOne p v - powerRankOne p w) ≤
      p * vecNorm (v - w) * (vecNorm v ^ (p - 1) + vecNorm w ^ (p - 1)) := by
  rw [matrixOperatorNorm_eq_l2_opNorm]
  have hp0 : 0 ≤ p := by linarith
  rcases le_total (vecNorm w) (vecNorm v) with h | h
  · refine (norm_powerRankOne_sub_le_of_le hp v w h).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg (vecNorm_nonneg _) _))
      (mul_nonneg hp0 (vecNorm_nonneg _))
  · rw [norm_sub_rev]
    have he : vecNorm (w - v) = vecNorm (v - w) :=
      norm_sub_rev (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)
    refine (norm_powerRankOne_sub_le_of_le hp w v h).trans ?_
    rw [he, mul_right_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (vecNorm_nonneg _) _))
      (mul_nonneg hp0 (vecNorm_nonneg _))

end AZCondensed.Slopes
