module

public import Homogenization.Ambient.HilbertFinite
public import Homogenization.Book.Ch02.MultiscaleEllipticity
import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.CoarseGraining.SharpBlockBounds.DiagonalSandwich
import SpontaneousStochasticity.Cellpair.Cost
import SpontaneousStochasticity.Cellpair.DoubledDensity
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! # Rayleigh bounds for the full coarse matrix and its pure-current block -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory

private theorem coarse_quadratic_nonneg {d : ℕ} (U : Domain d) (a : CoeffOn U) (P : BlockVec d) :
    0 ≤ blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U a) P) := by
  obtain ⟨X, _, hX, _⟩ := Cellpair.exists_cellpair_minimum_quadratic U a P
  rw [hX, Book.Ch02.average]
  apply mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
  exact integral_nonneg_of_ae (a.aeElliptic.mono fun x hx =>
    blockMatrixOfCoeff_quadratic_nonneg hx (X.eval x))

/-- The quadratic form of a full coarse matrix is bounded by the squared
Euclidean size of the slope times the operator norm. -/
theorem cellCoarse_quadratic_le_opNorm {d : ℕ} (U : Domain d) (a : CoeffOn U) (P : BlockVec d) :
    blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U a) P) ≤
      ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U a)‖ * blockVecDot P P := by
  let T := HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U a)
  let x := HilbertBlockVec.ofBlockVec P
  rw [← HilbertBlockVec.inner_ofBlockVec_applyBlockMat, ← HilbertBlockVec.norm_sq_ofBlockVec]
  change inner ℝ x (T x) ≤ ‖T‖ * ‖x‖ ^ 2
  calc
    _ ≤ ‖x‖ * ‖T x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

/-- A nonnegative uniform quadratic-form bound gives the corresponding
operator-norm bound, with constant one. -/
theorem cellCoarse_opNorm_le_of_quadratic_le {d : ℕ} (U : Domain d) (a : CoeffOn U)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ P : BlockVec d, blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U a) P) ≤
      C * blockVecDot P P) :
    ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U a)‖ ≤ C := by
  let A := Book.Ch02.coarseBlockMatrix U a
  let T := HilbertBlockVec.applyBlockMat A
  have he (x y : HilbertBlockVec d) : inner ℝ x (T y) =
      blockVecDot x.toBlockVec (blockMatVecMul A y.toBlockVec) := by
    simpa only [HilbertBlockVec.ofBlockVec_toBlockVec] using
      HilbertBlockVec.inner_ofBlockVec_applyBlockMat A x.toBlockVec y.toBlockVec
  have hsym : T.IsSymmetric := by
    intro x y
    change inner ℝ (T x) y = inner ℝ x (T y)
    rw [real_inner_comm y (T x), he, he]
    exact blockVecDot_blockMatVecMul_comm_of_isSymmetricBlockMat
      (Book.Ch02.isSymmetricBlockMat_coarseBlockMatrix U a) _ _
  change ‖T‖ ≤ C
  rw [T.norm_eq_iSup_rayleighQuotient hsym]
  apply ciSup_le
  intro x
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    real_inner_comm x (T x), he, RCLike.re_to_real,
    abs_of_nonneg (div_nonneg (coarse_quadratic_nonneg U a x.toBlockVec) (sq_nonneg _))]
  by_cases hx : x = 0
  · simpa only [hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), div_zero] using hC
  · have hs : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    apply (div_le_iff₀ hs).2
    rw [HilbertBlockVec.norm_sq_eq_blockVecDot]
    exact h x.toBlockVec

/-- The pure-current cost cannot exceed the full matrix norm. -/
theorem cellCost_le_coarseOpNorm {d : ℕ} [NeZero d] (U : Domain d) (a : CoeffOn U) :
    matrixNorm (Book.Ch02.sigmaStarInvCoarse U a) ≤
      ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U a)‖ := by
  obtain ⟨b, hb, he⟩ := (Cellpair.isGreatest_cellpair_pure_current U a).1
  have hsize : blockVecDot (0, b.toVec) (0, b.toVec) = 1 := by
    rw [blockVecDot, vecDot_zero_left, zero_add, ← HilbertVec.norm_sq_eq_vecDot, hb, one_pow]
  rw [he]
  simpa only [hsize, mul_one] using cellCoarse_quadratic_le_opNorm U a (0, b.toVec)

end SpontaneousStochasticity.Cellprob
