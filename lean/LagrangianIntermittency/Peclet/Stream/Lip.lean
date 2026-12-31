module

public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Lipschitz bound for a shell on a convex set

`|j x - j y| ≤ d² B |x - y|` when the induced derivative norm of the shell `j` is at most `B`
on a convex set containing `x` and `y`. Proved entrywise (one-dimensional mean value theorem
along the segment, then the operator norm is at most the sum of the absolute entries); the
constant `d²` is not sharp and does not matter (`C = C(d)`).
-/

public section

open Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem listream_opNorm_apply_le (D : ShellField.MatrixDerivative d) (v : Vec d) :
    matrixOperatorNorm (D v) ≤ ShellField.matrixDerivativeNorm D * vecNorm v := by
  rcases (vecNorm_nonneg v).eq_or_lt with h0 | hpos
  · have hv : v = 0 := vecNormSq_eq_zero (by rw [← vecNorm_sq_eq_vecNormSq, ← h0]; norm_num)
    have : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
    simp [hv, this]
  · have hw : vecNorm ((vecNorm v)⁻¹ • v) = 1 := by
      have e : vecNorm ((vecNorm v)⁻¹ • v) = |(vecNorm v)⁻¹| * vecNorm v := by
        unfold vecNorm
        rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
      rw [e, abs_of_pos (inv_pos.2 hpos)]
      exact inv_mul_cancel₀ hpos.ne'
    have h := ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm D _ hw.le
    have e : D v = vecNorm v • D ((vecNorm v)⁻¹ • v) := by
      rw [map_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [e]
    change ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (vecNorm v • D ((vecNorm v)⁻¹ • v))‖ ≤ _
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_comm]
    exact mul_le_mul_of_nonneg_right h hpos.le

/-- On a convex set where `|∇ j| ≤ B`, a shell is `d² B`-Lipschitz for the Euclidean norm. -/
theorem listream_shell_lip (j : ShellField d) {S : Set (Vec d)} (hS : Convex ℝ S) {B : ℝ}
    (hB : ∀ z ∈ S, ShellField.matrixDerivativeNorm (ShellField.deriv j z) ≤ B) {x y : Vec d}
    (hx : x ∈ S) (hy : y ∈ S) :
    matrixOperatorNorm (j x - j y) ≤ (d : ℝ) ^ 2 * B * vecNorm (x - y) := by
  have hB0 : 0 ≤ B := (ShellField.matrixDerivativeNorm_nonneg _).trans (hB x hx)
  have hent : ∀ i l : Fin d, |j x i l - j y i l| ≤ B * vecNorm (x - y) := fun i l ↦ by
    let L : Mat d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i l)
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • (x - y) ∈ S := fun t ht ↦
      hS.add_smul_sub_mem hy hx ht
    have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ L (j (y + t • (x - y))))
        (L (ShellField.deriv j (y + t • (x - y)) (x - y))) (Set.Icc (0 : ℝ) 1) t := fun t _ ↦ by
      have hpath : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
        simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
      exact (L.hasFDerivAt.comp_hasDerivAt t
        ((j.hasFDerivAt _).comp_hasDerivAt t hpath)).hasDerivWithinAt
    have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖L (ShellField.deriv j (y + t • (x - y)) (x - y))‖ ≤ B * vecNorm (x - y) := fun t ht ↦
      (abs_entry_le_matrixOperatorNorm _ i l).trans ((listream_opNorm_apply_le _ _).trans
        (mul_le_mul_of_nonneg_right ((hB _ (hmem t ⟨ht.1, ht.2.le⟩))) (vecNorm_nonneg _)))
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbd
    have e1 : L (j x) = j x i l := rfl
    have e2 : L (j y) = j y i l := rfl
    simpa [e1, e2] using h
  refine (matrixOperatorNorm_le_matrixFrobeniusNorm _).trans
    ((matrixFrobeniusNorm_le_sum_abs_entries _).trans ?_)
  calc ∑ i, ∑ l, |(j x - j y) i l| ≤ ∑ _i : Fin d, ∑ _l : Fin d, B * vecNorm (x - y) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ hent i l
    _ = (d : ℝ) ^ 2 * B * vecNorm (x - y) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end LagrangianIntermittency
