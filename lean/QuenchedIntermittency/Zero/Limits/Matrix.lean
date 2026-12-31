module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.cellIndex
import IntermittentField.Genealogy.Translated.Polar
import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.Analysis.Matrix.Order
import IntermittentField.Genealogy.Descent.Average

/-!
# Elementary matrix and cell-average inequalities for the upper bounds (`06-zero.tex:20`)

The upper bounds of Theorem 3.3 are those of *The intermittent field* (`quenched_exponents`, stated with `|𝔹_Q|_F^p`
and `(tr 𝕐_Q)^q`) once `|𝔹_Q ξ| ≤ |𝔹_Q|_F` and `ξ·𝕐_Q ξ ≤ tr 𝕐_Q` for unit `ξ` (`𝕐_Q` positive semidefinite).
-/

public section

open Homogenization Homogenization.Book.Ch02 AnomalousScaling

namespace QuenchedIntermittency.Zero

variable {d : ℕ}

/-- `|Sξ|² ≤ ⟨S, S⟩` for a unit vector `ξ` (Cauchy–Schwarz on the rows). -/
theorem qizero_vecNorm_sq_le_matInner (S : Mat d) {ξ : Vec d} (hξ : vecNorm ξ = 1) :
    vecNorm (matVecMul S ξ) ^ 2 ≤ matInner S S := by
  have h1 : ∑ j, ξ j * ξ j = 1 := by
    have := vecNorm_sq_eq_vecNormSq ξ
    rw [hξ] at this
    simpa [vecNormSq, vecDot] using this.symm
  rw [vecNorm_sq_eq_vecNormSq]
  simp only [matInner, matTranspose, vecNormSq, vecDot, matVecMul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ i, (∑ j, S i j * ξ j) * (∑ j, S i j * ξ j)
      ≤ ∑ i, (∑ j, S i j ^ 2) * (∑ j, ξ j ^ 2) := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = ∑ j, ∑ i, S i j * S i j := by
        simp only [sq] at h1 ⊢
        rw [h1, Finset.sum_comm]
        simp

/-- `0 ≤ ξ·Yξ ≤ tr Y` for a unit vector `ξ` and `Y` positive semidefinite. -/
theorem qizero_quad_bounds {Y : Mat d} (hY : Y.PosSemidef) {ξ : Vec d} (hξ : vecNorm ξ = 1) :
    0 ≤ vecDot ξ (matVecMul Y ξ) ∧ vecDot ξ (matVecMul Y ξ) ≤ Matrix.trace Y := by
  open scoped MatrixOrder in
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  have h1 : vecDot ξ (matVecMul (star S * S) ξ) = vecNorm (matVecMul S ξ) ^ 2 := by
    simpa [Matrix.star_eq_conjTranspose] using IntermittentField.gncells_quad_gram S ξ
  have h2 : Matrix.trace (star S * S) = matInner S S := by
    simp [matInner, matTranspose, Matrix.star_eq_conjTranspose]
  rw [h1, h2]
  exact ⟨sq_nonneg _, qizero_vecNorm_sq_le_matInner S hξ⟩

/-- Lower bound for the cell average of `g^q` from `c f² ≤ g` (Step 3). -/
theorem qizero_cellAvg_pow_ge {s : Set (Fin d → ℤ)} (hs : s.Finite) {f g : s → ℝ} {c q : ℝ}
    (hc : 0 ≤ c) (hq : 0 < q) (hf : ∀ y, 0 ≤ f y) (h : ∀ y, c * f y ^ 2 ≤ g y) :
    c ^ q * cellAvg s (fun y ↦ f y ^ (2 * q)) ≤ cellAvg s (fun y ↦ g y ^ q) := by
  rw [← IntermittentField.gndesc_cellAvg_const_mul hs]
  refine IntermittentField.gndesc_cellAvg_mono hs fun y ↦ ?_
  have h2 : (f y ^ 2) ^ q = f y ^ (2 * q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf y)]; norm_num
  calc c ^ q * f y ^ (2 * q) = (c * f y ^ 2) ^ q := by
        rw [Real.mul_rpow hc (sq_nonneg _), h2]
    _ ≤ g y ^ q := Real.rpow_le_rpow (mul_nonneg hc (sq_nonneg _)) (h y) hq.le

/-- Upper bound for the spatial average by the Frobenius one, for a unit vector. -/
theorem qizero_cellAvg_rpow_le_matInner {s : Set (Fin d → ℤ)} (hs : s.Finite) (B : s → Mat d)
    {ξ : Vec d} (hξ : vecNorm ξ = 1) {p : ℝ} (hp : 0 < p) :
    cellAvg s (fun y ↦ vecNorm (matVecMul (B y) ξ) ^ p) ≤
      cellAvg s (fun y ↦ matInner (B y) (B y) ^ (p / 2)) := by
  refine IntermittentField.gndesc_cellAvg_mono hs fun y ↦ ?_
  have : vecNorm (matVecMul (B y) ξ) ^ p = (vecNorm (matVecMul (B y) ξ) ^ 2) ^ (p / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (vecNorm_nonneg _)]; norm_num
    congr 1; ring
  rw [this]
  exact Real.rpow_le_rpow (sq_nonneg _) (qizero_vecNorm_sq_le_matInner _ hξ) (by positivity)

end QuenchedIntermittency.Zero
