module

public import MatrixChaos.Composition.Signed.Ibp.Basic
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.testMatrix
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Rank-one test matrices `v ⊗ e` and divergence-free fields

`sections/07-pf-composition.tex:8-13`: `⟨v ⊗ e, F⟩ = ∫ v · (F e)`, and for a divergence-free
`v ∈ C_c¹` and `Y ∈ C¹`, `∫ v · ((DY)ᵀ e) = 0`.
-/

public section

open MeasureTheory Matrix

namespace MatrixChaos

variable {d : ℕ}


/-- The pairing with `v ⊗ e` is `∫ v · (F e)`. -/
theorem funPairing_testMatrix_eq_integral_dotProduct
    {Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤}
    {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {e : Fin d → ℝ} (hΦ : ∀ i j x, Φ i j x = v x i * e j)
    (F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    funPairing (testMatrix Φ) F = ∫ x, v x ⬝ᵥ (F x *ᵥ e) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    testMatrix, Matrix.of_apply, hΦ, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- For `Y` of class `C¹` and a divergence-free `v ∈ C_c¹`, `∫ v · ((DY)ᵀ e) = 0`. -/
theorem integral_dotProduct_jacobian_transpose_eq_zero {Y : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hY : ContDiff ℝ 1 Y) {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (hdiv : ∀ x, (jacobian v x).trace = 0) (e : Fin d → ℝ) :
    ∫ x, v x ⬝ᵥ ((jacobian Y x)ᵀ *ᵥ e) = 0 := by
  have h := integral_frob_jacobian_transpose hY (Φ := fun i j x => v x i * e j)
    (fun i j => (contDiff_pi.1 hv i).mul contDiff_const)
    (fun i j => (hvc.comp_left (g := fun u : Fin d → ℝ => u i) rfl).mul_right)
  have e1 : ∀ x, frob (Matrix.of fun i j => v x i * e j) (jacobian Y x)ᵀ =
      v x ⬝ᵥ ((jacobian Y x)ᵀ *ᵥ e) := by
    intro x
    simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ x j, (jacobian (fun z i => v z i * e j) x).trace = 0 := by
    intro x j
    have : (fun z i => v z i * e j) = fun z => e j • v z := by
      ext z i; simp [mul_comm]
    have hj : jacobian (fun z i => v z i * e j) x = e j • jacobian v x := by
      rw [this]
      ext a b
      simp only [jacobian, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [fderiv_fun_const_smul ((hv.differentiable one_ne_zero) x) (e j)]
      simp
    rw [hj, Matrix.trace_smul, hdiv, smul_zero]
  simp only [e1, e2, zero_mul, Finset.sum_const_zero, integral_zero, neg_zero] at h
  exact h

end MatrixChaos
