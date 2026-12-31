module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
import MatrixChaos.Composition.Instance.GaussianSpatial
import MatrixChaos.Composition.Instance.Kernel
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The covariance of a divergence free field is divergence free

For the covariance `Q_ik(z) = E[ψ_i(z) ψ_k(0)]` of a smooth Gaussian field `ψ` with `div ψ = 0`,
`∑_i ∂_i Q_ik = E[(div ψ)(z) ψ_k(0)] = 0` (Assumption 3.1, `sections/01-statements.tex:209-212`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ} {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The columns of the covariance have zero divergence. -/
theorem IsIsotropicDivFreeCov.sum_fderiv_eq_zero (hQ : IsIsotropicDivFreeCov Q)
    (z : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ∑ i, fderiv ℝ (fun w => Q w i k) z (EuclideanSpace.single i 1) = 0 := by
  obtain ⟨⟨Ω, mΩ, P, ψ, hP, hg, hm, _, _, hs, hdiv, hcov, _⟩, _⟩ := hQ
  let X (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) := ψ ω x i
  have hg' : IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P :=
    (hg.comp_right (fun p : Fin d × EuclideanSpace ℝ (Fin d) => p.2)).comp_left
      (fun p => ContinuousLinearMap.proj p.1)
  have hc (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ∫ ω, X i x ω ∂P = 0 := by
    change ∫ ω, (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) (ψ ω x) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ (hg.hasGaussianLaw_eval x).integrable, hm, map_zero]
  have hsm (i : Fin d) (ω : Ω) : ContDiff ℝ (⊤ : ℕ∞) (fun x => X i x ω) :=
    contDiff_pi.mp (hs ω) i
  have hz : MemLp (fun ω => ψ ω 0 k) 2 P := (hg'.hasGaussianLaw_eval (k, 0)).memLp_two
  have hG := (compGaussian_iteratedFDeriv hg' hc hsm 1).1
  have hint (i : Fin d) : Integrable (fun ω => fderiv ℝ (fun y => X i y ω) z
      (EuclideanSpace.single i 1) * ψ ω 0 k) P := by
    have := ((hG.hasGaussianLaw_eval (((i, fun _ => EuclideanSpace.single i 1), z))).memLp_two
      ).integrable_mul hz
    simpa only [iteratedFDeriv_one_apply, Pi.mul_def] using this
  have hQ' (i : Fin d) : (fun w => Q w i k) = fun y => ∫ ω, X i y ω * ψ ω 0 k ∂P :=
    funext fun w => hcov w i k
  simp_rw [hQ', compGaussian_fderiv_integral_mul hg' hc hsm _ hz]
  rw [← integral_finsetSum _ fun i _ => hint i]
  refine integral_eq_zero_of_ae (.of_forall fun ω => ?_)
  simp only [Pi.zero_apply]
  rw [← Finset.sum_mul]
  have h := hdiv ω z
  simp only [Matrix.trace, Matrix.diag, jacobian, of_apply] at h
  have hsum : ∑ i, (fderiv ℝ (fun y => X i y ω) z) (EuclideanSpace.single i 1) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    simp only [X]
    rw [fderiv_apply ((hs ω).differentiable (by simp) z)]
    rfl
  rw [hsum, zero_mul]

end MatrixChaos
