module

public import SpontaneousStochasticity.Cellprob.MatrixDefectBound
public import SpontaneousStochasticity.Cellprob.Factors
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl

/-! # The matrix bound at each depth from one term of the weighted error -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02

/-- At the source exponent `s=1/4`, multiplication by the square root
of the cell side cancels the adverse factor from the depth weight. -/
theorem cellMatrix_weighted_le_defect {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) (D : CellIndex Q)
    (a : TriadicCoeffFamily d) {sigma : ℝ} (hs : 0 < sigma) :
    let Y := Book.Ch02.HomogenizationErrorOnCube Q (1 / 4) .infinity (.finite 2)
      a (scalarMatrix (d := d) sigma)
    cubeScaleFactor D.2.1 ^ (1 / 2 : ℝ) *
      ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix (cubeDomain D.2.1)
        (a.coeffOn D.2.1))‖ ≤
      (2 * cubeScaleFactor Q ^ (1 / 2 : ℝ) * max sigma sigma⁻¹ /
        (1 - (3 : ℝ) ^ (-1 / 2 : ℝ))) * (1 + Y ^ 2) := by
  intro Y
  let R := D.2.1
  let n := D.1
  let a₀ := scalarMatrix (d := d) sigma
  let discount := 1 - (3 : ℝ) ^ (-1 / 2 : ℝ)
  let v (k : ℕ) := (3 : ℝ) ^ ((-1 / 2 : ℝ) * (k : ℝ))
  have hd0 : 0 < discount := by
    refine sub_pos.mpr ?_
    rw [← Real.rpow_zero (3 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hd1 : discount ≤ 1 := sub_le_self _ (Real.rpow_nonneg (by norm_num) _)
  have hv0 (k : ℕ) : 0 ≤ v k := Real.rpow_nonneg (by norm_num) _
  have hv1 : v n ≤ 1 := by
    rw [← Real.rpow_zero (3 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num : (-1 / 2 : ℝ) ≤ 0) (Nat.cast_nonneg n))
  have hw (k : ℕ) : Book.Ch02.geometricWeight (1 / 4) 2 k = discount * v k := by
    dsimp only [Book.Ch02.geometricWeight, Book.Ch02.geometricDiscount, discount, v]
    norm_num
  have hscale : cubeScaleFactor R ^ (1 / 2 : ℝ) =
      cubeScaleFactor Q ^ (1 / 2 : ℝ) * v n := by
    rw [cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth D.2.2,
      Real.div_rpow (by unfold cubeScaleFactor; positivity) (by positivity)]
    change _ = _ * (3 : ℝ) ^ ((-1 / 2 : ℝ) * (n : ℝ))
    rw [← Real.rpow_natCast (3 : ℝ), ← Real.rpow_mul (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num)]
    congr 2
    ring
  let M := Book.Ch02.normalizedBlockResponseMax R a a₀
  let depthMax (k : ℕ) := Book.Ch02.maxDescendantNormalizedBlockResponseAtScale
    Q (Q.scale - (k : ℤ)) a a₀
  have hR : R ∈ descendantsAtScale Q (Q.scale - (n : ℤ)) := by
    rw [descendantsAtScale_eq_descendantsAtDepth Q (sub_le_self _ (by positivity)),
      show Q.scale - (Q.scale - (n : ℤ)) = (n : ℤ) by omega, Int.toNat_natCast]
    exact D.2.2
  have hMD : M ≤ depthMax n :=
    normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale a a₀ hR
  have hterm : Book.Ch02.geometricWeight (1 / 4) 2 n * depthMax n ≤ Y ^ 2 := by
    rw [homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q (by norm_num) a a₀]
    exact (summable_geometricWeight_two_mul_maxDescendantNormalizedBlockResponseAtScale
      Q a a₀ (by norm_num)).le_tsum n (fun k _ => by
        change 0 ≤ Book.Ch02.geometricWeight (1 / 4) 2 k * depthMax k
        rw [hw]
        exact mul_nonneg (mul_nonneg hd0.le (hv0 k))
          (maxDescendantNormalizedBlockResponseAtScale_nonneg Q
            (sub_le_self _ (by positivity)) a a₀))
  have hweighted : v n * M ≤ discount⁻¹ * Y ^ 2 := by
    have H := (mul_le_mul_of_nonneg_left hMD (by rw [hw]; positivity [hv0 n])).trans hterm
    rw [hw, mul_assoc] at H
    exact (le_inv_mul_iff₀ hd0).2 H
  have hnorm := cellCoarse_norm_le_normalizedResponse R a hs
  have hside : 0 ≤ cubeScaleFactor Q ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (by unfold cubeScaleFactor; positivity) _
  let C := 2 * cubeScaleFactor Q ^ (1 / 2 : ℝ) * max sigma sigma⁻¹
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hside) (hs.le.trans (le_max_left _ _))
  calc
    _ ≤ cubeScaleFactor R ^ (1 / 2 : ℝ) * ((2 + 2 * M) * max sigma sigma⁻¹) :=
      mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (by unfold cubeScaleFactor; positivity) _)
    _ = C * (v n + v n * M) := by rw [hscale]; dsimp only [C]; ring
    _ ≤ C * (1 + discount⁻¹ * Y ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hv1 hweighted) hC
    _ ≤ (C / discount) * (1 + Y ^ 2) := by
      have h := (one_le_inv₀ hd0).2 hd1
      refine (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) hC).trans_eq ?_
      rw [div_eq_mul_inv, ← mul_one_add]
      ring

end SpontaneousStochasticity.Cellprob
