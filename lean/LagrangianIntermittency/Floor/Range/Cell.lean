module

public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.cellMoment
public import LagrangianIntermittency.Frozen.Defs.cellGradientSum

import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.SecondOrder.Slopes.Translate
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix

/-! # The cell moment of AZ at the identity rotation (`sections/06-floor.tex:63-70`)

For the rotation `Id`, AZ's `cellMoment M n ξ e' p m Id ω` is the cell average of
`|e' · 𝔹_Q ξ|^p` (`lirange_cellMoment_eq`), and `|w|^p ≤ d^{p/2} ∑_i |w_i|^p`, so that
`I_{m,n}(p;ξ) ≤ 3^{-p(m-n)} d^{p/2} ∑_i cellMoment M n ξ e_i p m Id ω`. -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

/-- At the corner `z = 0` AZ's cell matrix of `y` is the cube matrix of `y + □_n` in `□_m`. -/
theorem lirange_cellMatrix_eq_cubeMatrix [NeZero d] (M : ABKModel d) {n m : ℤ} (hl : n + 2 ≤ m)
    (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
    cellMatrix M.nu_pos hl (z := 0) (z' := y.1) (by simp) ω =
      cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω := by
  have := cubeMatrix_eq_cellMatrix M.nu_pos hl (z := 0) (z' := y.1) (by simp) ω
  rw [show latticePt n (0 : Fin d → ℤ) = 0 by funext i; simp [latticePt]] at this
  exact this.symm

/-- AZ's cell moment at the identity rotation is the cell average of `|e' · 𝔹_Q ξ|^p`. -/
theorem lirange_cellMoment_eq (M : ABKModel d) {n m : ℤ} (hnm : n + 2 ≤ m) (ξ e' : Vec d) (p : ℝ)
    (ω : ℤ → ShellField d) :
    haveI := neZero_of_model M
    cellMoment M n ξ e' p m 1 ω = cellAvg (cellIndex d n (m - 2)) fun y ↦
      |vecDot e' (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ)| ^ p := by
  have := neZero_of_model M
  have := (finite_cellIndex d n (m - 2)).fintype
  rw [cellMoment_eq_cellMatrix M hnm, cellAvg, finsum_eq_sum_of_fintype]
  have h0 : ((1 : Matrix.orthogonalGroup (Fin d) ℝ).1 : Mat d) = 1 := rfl
  rw [h0, SecondOrder.so_envPull_one_zero]
  refine congrArg (· / _) (Finset.sum_congr rfl fun y _ ↦ ?_)
  rw [lirange_cellMatrix_eq_cubeMatrix M hnm y ω]
  have h1 : matVecMul (matTranspose (1 : Mat d)) ξ = ξ := by
    funext i; simp [matVecMul, matTranspose, Matrix.one_apply]
  rw [h1, vecDot_comm, vecDot_matVecMul_transpose, vecDot_comm]

/-- `|w|^p ≤ d^{p/2-1} ∑_i |e_i · w|^p` for `p ≥ 2`. -/
theorem lirange_vecNorm_rpow_le (w : Vec d) {p : ℝ} (hp : 2 ≤ p) :
    vecNorm w ^ p ≤ (d : ℝ) ^ (p / 2 - 1) * ∑ i, |vecDot (Pi.single i 1) w| ^ p := by
  have hS : vecNorm w ^ 2 = ∑ i, |w i ^ 2| := by
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (sq_nonneg _), sq]
  have h1 : vecNorm w ^ p = (∑ i, |w i ^ 2|) ^ (p / 2) := by
    rw [← hS, ← Real.rpow_natCast, ← Real.rpow_mul (vecNorm_nonneg w)]
    congr 1
    push_cast
    ring
  rw [h1]
  refine (Real.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ) (f := fun i ↦ w i ^ 2)
    (by linarith)).trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_fin, vecDot_single_left]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  push_cast
  ring

/-- `I_{m,n}(p;ξ) ≤ 3^{-p(m-n)} d^{p/2-1} ∑_i cellMoment M n ξ e_i p m Id ω`, for `p ≥ 2`. -/
theorem lirange_gradSum_le (M : ABKModel d) {p : ℝ} (hp : 2 ≤ p) {n m : ℤ} (hnm : n + 2 ≤ m)
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    cellGradientSum M p m n ξ ω ≤ ((3 : ℝ) ^ (-(m - n))) ^ p * ((d : ℝ) ^ (p / 2 - 1) *
      ∑ i : Fin d, cellMoment M n ξ (Pi.single i 1) p m 1 ω) := by
  have := neZero_of_model M
  have := (finite_cellIndex d n (m - 2)).fintype
  simp only [cellGradientSum, lirange_cellMoment_eq M hnm, cellAvg, finsum_eq_sum_of_fintype]
  rw [← Finset.sum_div, Finset.sum_comm, ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [Real.mul_rpow (zpow_nonneg (by norm_num) _) (vecNorm_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact lirange_vecNorm_rpow_le _ hp

end LagrangianIntermittency
