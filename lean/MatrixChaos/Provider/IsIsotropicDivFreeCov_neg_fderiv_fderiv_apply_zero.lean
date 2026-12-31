module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.chat
import MatrixChaos.Frozen.hasCov_jacobian_chat
import MatrixChaos.Composition.Instance.GaussianSpatial
import MatrixChaos.Composition.Instance.Kernel
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Proof of `MatrixChaos.IsIsotropicDivFreeCov.neg_fderiv_fderiv_apply_zero` (`-∂_j ∂_l Q_ik(0) = Ĉ_ijkl`): the
covariance of the Gaussian Jacobian `Dψ(0)` (`hasCov_jacobian_chat`) is the negative Hessian of `Q` at the origin, by
differentiating `Q z = E[ψ(z) ψ(0)ᵀ]` in both variables. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

private theorem covariance_fderiv_const_sub
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => f (x - y)) 0 v = -fderiv ℝ f x v := by
  have hc := (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin d))).const_sub x
  have h : HasFDerivAt f (fderiv ℝ f x) (x - 0) := by simpa only [sub_zero] using hf.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => f (x - y))
      ((fderiv ℝ f x).comp (-ContinuousLinearMap.id ℝ _)) 0 := h.comp 0 hc
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg]

/-- The normalized covariance of the Jacobian is the negative Hessian of the spatial kernel. -/
theorem IsIsotropicDivFreeCov.neg_fderiv_fderiv_apply_zero (hd : 2 ≤ d)
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hQ : IsIsotropicDivFreeCov Q)
    (i j k l : Fin d) :
    -fderiv ℝ (fun z => fderiv ℝ (fun w => Q w i k) z (EuclideanSpace.single l 1)) 0
        (EuclideanSpace.single j 1) = chat d i j k l := by
  have hQik : ContDiff ℝ (⊤ : ℕ∞) (fun z => Q z i k) :=
    contDiff_pi.mp (contDiff_pi.mp hQ.contDiff i) k
  obtain ⟨⟨Ω, mΩ, P, ψ, hP, hg, hm, hstat, hiso, hs, hdiv, hcov, hnorm⟩, _⟩ := hQ
  let e : Fin d → ℝ := Pi.single ⟨0, by omega⟩ 1
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hJ := hasCov_jacobian_chat hd hg hm hstat hiso
    (fun ω => (hs ω).of_le (by simp)) hdiv he
  let X (a : Fin d) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) := ψ ω x a
  have hg' : IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P :=
    (hg.comp_right (fun p : Fin d × EuclideanSpace ℝ (Fin d) => p.2)).comp_left
      (fun p => ContinuousLinearMap.proj p.1)
  have hm' (a : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ∫ ω, X a x ω ∂P = 0 := by
    change ∫ ω, (ContinuousLinearMap.proj a : (Fin d → ℝ) →L[ℝ] ℝ) (ψ ω x) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ (hg.hasGaussianLaw_eval x).integrable, hm, map_zero]
  have hs' (a : Fin d) (ω : Ω) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x => X a x ω) := contDiff_pi.mp (hs ω) a
  have hD (a b : Fin d) (ω : Ω) :
      fderiv ℝ (fun z => X a z ω) 0 (EuclideanSpace.single b 1) = jacobian (ψ ω) 0 a b := by
    have h := (ContinuousLinearMap.proj a : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp 0
      ((hs ω).differentiable (by simp) 0).hasFDerivAt
    exact congrArg (fun L => L (EuclideanSpace.single b 1)) h.fderiv
  have hpair (x y : EuclideanSpace ℝ (Fin d)) :
      (∫ ω, X k y ω * X i x ω ∂P) = Q (x - y) i k := by
    have h := ((hstat (-y)).comp
      (u := fun f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ => f x i * f y k) (by fun_prop)).integral_eq
    rw [hcov]
    simpa only [X, Function.comp_apply, add_neg_cancel, sub_eq_add_neg, mul_comm] using h.symm
  let A (x : EuclideanSpace ℝ (Fin d)) := ∫ ω, X i x ω * jacobian (ψ ω) 0 k l ∂P
  have hfirst :
      (fun x => fderiv ℝ (fun w => Q w i k) x (EuclideanSpace.single l 1)) = -A := by
    funext x
    have h := compGaussian_fderiv_integral_mul hg' hm' hs' k
      (hg'.hasGaussianLaw_eval (i, x)).memLp_two 0 (EuclideanSpace.single l 1)
    have hfun : (fun y => ∫ ω, X k y ω * X i x ω ∂P) = fun y => Q (x - y) i k :=
      funext (hpair x)
    rw [hfun, covariance_fderiv_const_sub (hQik.differentiable (by simp) x)] at h
    simp only [hD, mul_comm (jacobian (ψ _) 0 k l)] at h
    change _ = -(∫ ω, X i x ω * jacobian (ψ ω) 0 k l ∂P)
    simpa only [neg_neg] using congrArg Neg.neg h
  rw [hfirst, fderiv_neg, _root_.neg_apply, neg_neg]
  change fderiv ℝ (fun x => ∫ ω, X i x ω * jacobian (ψ ω) 0 k l ∂P) 0
    (EuclideanSpace.single j 1) = _
  rw [compGaussian_fderiv_integral_mul hg' hm' hs' i (hJ.1 k l).1]
  simp only [hD]
  have h := congrFun (congrFun (congrFun (congrFun hJ.2 i) j) k) l
  change (∫ ω, jacobian (ψ ω) 0 i j * jacobian (ψ ω) 0 k l ∂P) = _ at h
  rw [hnorm e he, one_mul] at h
  exact h

end MatrixChaos.Provider
