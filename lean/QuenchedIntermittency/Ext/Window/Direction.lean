module

public import IntermittentField.Crossover.Columns.Moments
import AnomalousScaling.Prelim.Defs.Rotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Subquadratic signed-permutation directional test -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

/-- At every positive order at most two, the signed-permutation orbit of a unit
direction detects at least `1/d` of the Frobenius moment of a matrix. -/
theorem qwindow_signedPerm_orbit_subquadratic {d : ℕ} [NeZero d] [Fintype (Signed d)]
    [Nonempty (Signed d)] (B : Mat d) (e : Vec d) (he : vecNorm e = 1)
    {p : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) :
    matrixFrobeniusNorm B ^ p / d ≤
      (∑ S : Signed d, vecNorm (B.mulVec (S.1.mulVec e)) ^ p) / Fintype.card (Signed d) := by
  by_cases hp₁ : 1 ≤ p
  · simpa only [div_eq_mul_inv, mul_comm] using columns_orbit_power_le_two B e he hp₁ hp₂
  let F := matrixFrobeniusNorm B
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  rcases hF.eq_or_lt with hzero | hpos
  · rw [show matrixFrobeniusNorm B = 0 from hzero.symm, Real.zero_rpow hp.ne', zero_div]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
      (Nat.cast_nonneg _)
  let x (S : Signed d) := vecNorm (B.mulVec (S.1.mulVec e))
  have hpoint (S : Signed d) : x S ≤ x S ^ p * F ^ (1 - p) := by
    have hS : S.1 ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
      (Matrix.mem_orthogonalGroup_iff _ _).2 S.2.mul_transpose_self
    have hn : vecNorm (S.1.mulVec e) = 1 := (vecNorm_matVecMul_orthogonal hS e).trans he
    have hs := vecNormSq_matVecMul_le_matrixFrobeniusNormSq_mul_vecNormSq B (S.1.mulVec e)
    rw [← vecNorm_sq_eq_vecNormSq (S.1.mulVec e), hn, one_pow, mul_one,
      ← vecNorm_sq_eq_vecNormSq] at hs
    have hx : x S ≤ F :=
      (sq_le_sq₀ (vecNorm_nonneg _) hF).1 (hs.trans_eq
        (Real.sq_sqrt (matrixFrobeniusNormSq_nonneg B)).symm)
    have hx0 : 0 ≤ x S := vecNorm_nonneg _
    calc
      x S = x S ^ p * x S ^ (1 - p) := by
        rw [← Real.rpow_add' hx0 (by linarith : p + (1 - p) ≠ 0),
          show p + (1 - p) = 1 by ring, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0 hx
        (sub_nonneg.mpr (le_of_not_ge hp₁))) (Real.rpow_nonneg hx0 _)
  have h₁ : F / d ≤ (∑ S, x S) / Fintype.card (Signed d) := by
    simpa only [Real.rpow_one, div_eq_mul_inv, mul_comm] using
      columns_orbit_power_le_two B e he (p := 1) le_rfl one_le_two
  have hsum : (∑ S, x S) ≤ (∑ S, x S ^ p) * F ^ (1 - p) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun S _ ↦ hpoint S
  apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hpos (1 - p))).1
  change F ^ p / d * F ^ (1 - p) ≤ ((∑ S, x S ^ p) / Fintype.card (Signed d)) * F ^ (1 - p)
  rw [div_mul_eq_mul_div, ← Real.rpow_add hpos, show p + (1 - p) = 1 by ring, Real.rpow_one,
    div_mul_eq_mul_div]
  exact h₁.trans (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _))

end QuenchedIntermittency
