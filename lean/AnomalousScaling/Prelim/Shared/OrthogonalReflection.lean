module

public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp

/-!
# Transitivity of `O(d)` on spheres

Two vectors of equal length are exchanged by a reflection. Used for the isotropy of the one-shell
covariance (AZ, `e.fr.iso`) and for the Haar identity of AZ, §5.
-/

public section

namespace AnomalousScaling.Fresh

open Matrix

/-- If `x` and `w` have the same length, some orthogonal matrix maps `x` to `w`. -/
theorem exists_orthogonalGroup_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n] (x w : n → ℝ)
    (h : x ⬝ᵥ x = w ⬝ᵥ w) : ∃ R : Matrix.orthogonalGroup n ℝ, R.1 *ᵥ x = w := by
  set v : n → ℝ := x - w with hv
  set c : ℝ := 2 / (v ⬝ᵥ v) with hc
  set H : Matrix n n ℝ := 1 - c • vecMulVec v v with hH
  have hcc : c * c * (v ⬝ᵥ v) = c + c := by
    rw [hc]
    rcases eq_or_ne (v ⬝ᵥ v) 0 with h0 | h0
    · simp [h0]
    · field_simp
      ring
  have hsymm : Hᵀ = H := by
    simp [hH, transpose_vecMulVec]
  have hmem : H ∈ Matrix.orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff, hsymm, hH]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
    rw [smul_sub c, smul_smul, ← mul_assoc, hcc, add_smul]
    abel
  refine ⟨⟨H, hmem⟩, ?_⟩
  have hvx : v ⬝ᵥ v = 2 * (v ⬝ᵥ x) := by
    simp only [hv, sub_dotProduct, dotProduct_sub, dotProduct_comm w x, ← h]
    ring
  change H *ᵥ x = w
  rw [hH, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  rcases eq_or_ne (v ⬝ᵥ v) 0 with h0 | h0
  · have hxw : x = w := sub_eq_zero.1 (hv ▸ dotProduct_self_eq_zero.1 h0)
    simp [hc, h0, hxw]
  · have hvx0 : v ⬝ᵥ x ≠ 0 := fun h' => h0 (by rw [hvx, h', mul_zero])
    have h1 : c * (v ⬝ᵥ x) = 1 := by
      rw [hc, hvx]
      field_simp
    rw [h1, one_smul, hv, sub_sub_cancel]

end AnomalousScaling.Fresh
