module

public import MatrixChaos.Composition.NvJacobian.Gaussian
public import MatrixChaos.Frozen.Defs.chat
import MatrixChaos.Composition.Instance.Kernel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The covariance density of the transposed Jacobian is `Ĉ`

Assumption 3.1 normalizes `-∂_j ∂_l Q_ik(0) = Ĉ_ijkl` (`neg_fderiv_fderiv_apply_zero`,
`01-statements.tex:211`); the covariance density `nvCov` of the entries `∂_k W_l` of the transposed Jacobian
is therefore `Ĉ`, by the symmetry of second derivatives of `Q` and `Ĉ_jilk = Ĉ_ijkl`.
-/

public section

open Matrix

namespace MatrixChaos

variable {d : ℕ} {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem chat_swap (i j k l : Fin d) : chat d i j k l = chat d j i l k := by
  have e (a b : Fin d) : (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 := by
    simp only [eq_comm]
  simp only [chat, isoTensor]
  rw [e j i, e l k]
  ring

private theorem fderiv_fderiv_symm (hQ : IsIsotropicDivFreeCov Q) (i k a b : Fin d) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => Q w i k) z (EuclideanSpace.single a 1)) 0
        (EuclideanSpace.single b 1) =
      fderiv ℝ (fun z => fderiv ℝ (fun w => Q w i k) z (EuclideanSpace.single b 1)) 0
        (EuclideanSpace.single a 1) := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun w => Q w i k) :=
    contDiff_pi.mp (contDiff_pi.mp hQ.contDiff i) k
  have hd : Differentiable ℝ (fderiv ℝ (fun w => Q w i k)) :=
    (hF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have h (v w : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun z => fderiv ℝ (fun w => Q w i k) z v) 0 w =
        fderiv ℝ (fderiv ℝ (fun w => Q w i k)) 0 w v := by
    rw [fderiv_clm_apply (hd 0) (differentiableAt_const v)]
    simp
  rw [h, h]
  exact ((hF.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]))
    _ _

/-- The covariance density `nvCov` of `∂_k W_l` is `Ĉ_{klk'l'}`. -/
theorem nvCov_eq_chat (hQ : IsIsotropicDivFreeCov Q)
    (hC : ∀ i j k l : Fin d, -fderiv ℝ (fun z => fderiv ℝ (fun w => Q w i k) z
      (EuclideanSpace.single l 1)) 0 (EuclideanSpace.single j 1) = chat d i j k l)
    (k l k' l' : Fin d) : nvCov Q k l k' l' = chat d k l k' l' := by
  have h : nvCov Q k l k' l' = chat d l k l' k' := by
    simp only [nvCov, iteratedFDeriv_one_apply]
    rw [fderiv_fderiv_symm hQ, ← hC l k l' k']
  rw [h, chat_swap]

end MatrixChaos
