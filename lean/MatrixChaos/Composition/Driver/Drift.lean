module

public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
import MatrixChaos.Composition.Cocycle.DivFree
import MatrixChaos.Composition.Instance.Covariance
import MatrixChaos.Composition.Instance.Kernel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Second-order drift identities of the noise increments

For an increment `Δ = W_{u'} - W_u` of the composition noise (`sections/01-statements.tex:216-221`) with the
covariance `Q` of Assumption 3.1 (stationary, `div = 0`), at a point `x`: `∑_m E[∂_a Δ_m ∂_m Δ_b] = 0` and
`∑_m E[Δ_m ∂_m ∂_a Δ_b] = 0`. By the covariance formula of `integral_iteratedFDeriv_increment_mul` both are
`±(u' - u)` times `∑_m ∂_m ∂_a Q_{mb}(0)`, which vanishes since the columns of `Q` have zero divergence. They
are the second-order analogues of `IsFlowDriver.drift_zero` (which is the first-order identity
`∑_k E[∂_k Δ_i Δ_k] = 0`), needed for the Stratonovich correction of the backward Euler sums at `θ = 1/2`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem drift_fderiv_apply {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z => fderiv ℝ f z v) 0 w = fderiv ℝ (fderiv ℝ f) 0 w v := by
  have hc : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)) 0
  simp [fderiv_clm_apply hc (differentiableAt_const v)]

/-- The columns of `Q` have zero divergence, so the mixed second derivatives contract to zero. -/
private theorem drift_hess_sum (hQ : IsIsotropicDivFreeCov Q) (a b : Fin d) :
    ∑ m, fderiv ℝ (fun z => fderiv ℝ (fun w => Q w m b) z (EuclideanSpace.single a 1)) 0
      (EuclideanSpace.single m 1) = 0 := by
  have hf (m : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun w => Q w m b) :=
    contDiff_pi.mp (contDiff_pi.mp hQ.contDiff m) b
  have hsym (m : Fin d) :
      fderiv ℝ (fun z => fderiv ℝ (fun w => Q w m b) z (EuclideanSpace.single a 1)) 0
        (EuclideanSpace.single m 1) =
      fderiv ℝ (fun z => fderiv ℝ (fun w => Q w m b) z (EuclideanSpace.single m 1)) 0
        (EuclideanSpace.single a 1) := by
    rw [drift_fderiv_apply (hf m), drift_fderiv_apply (hf m)]
    exact ((hf m).contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq _ _
  have hdiff (m : Fin d) : DifferentiableAt ℝ
      (fun z => fderiv ℝ (fun w => Q w m b) z (EuclideanSpace.single m 1)) 0 :=
    (((hf m).fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable (by simp) 0
  have hT : (fun z => ∑ m, fderiv ℝ (fun w => Q w m b) z (EuclideanSpace.single m 1)) =
      fun _ => 0 := funext fun z => hQ.sum_fderiv_eq_zero z b
  have h := congrArg (fun L => L (EuclideanSpace.single a 1))
    (fderiv_fun_sum (u := Finset.univ) (x := 0) fun m _ => hdiff m)
  simp only [hT, sum_apply] at h
  simp only [hsym]
  simpa using h.symm

/-- `∑_m E[∂_a Δ_m(x) ∂_m Δ_b(x)] = 0` for an increment `Δ = W_{u'} - W_u`, with integrable terms. -/
theorem IsCompNoise.sum_integral_fderiv_mul_fderiv (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {u u' : ℝ≥0} (hu : u ≤ u') (x : EuclideanSpace ℝ (Fin d))
    (a b : Fin d) :
    (∀ m, Integrable (fun ω =>
      fderiv ℝ (fun y => (W u' ω y - W u ω y) m) x (EuclideanSpace.single a 1) *
      fderiv ℝ (fun y => (W u' ω y - W u ω y) b) x (EuclideanSpace.single m 1)) P) ∧
    ∑ m, ∫ ω, fderiv ℝ (fun y => (W u' ω y - W u ω y) m) x (EuclideanSpace.single a 1) *
      fderiv ℝ (fun y => (W u' ω y - W u ω y) b) x (EuclideanSpace.single m 1) ∂P = 0 := by
  let := hW.gaussian.isProbabilityMeasure
  have hG (m c : Fin d) := (hW.gaussian_iteratedFDeriv_increment u u' 1 m x
    (fun _ => EuclideanSpace.single c (1 : ℝ))).1
  have hI (m : Fin d) := hW.integral_iteratedFDeriv_increment_mul hQ hu 1 1 m b x x
    (fun _ => EuclideanSpace.single a 1) (fun _ => EuclideanSpace.single m 1)
  simp only [iteratedFDeriv_one_apply, sub_self, smul_zero] at hI
  refine ⟨fun m => ?_, ?_⟩
  · have := ((hG m a).memLp_two).integrable_mul ((hW.gaussian_iteratedFDeriv_increment u u' 1 b x
      fun _ => EuclideanSpace.single m 1).1.memLp_two)
    simpa only [iteratedFDeriv_one_apply, Pi.mul_def] using this
  · simp only [hI, intervalIntegral.integral_mul_const, ← Finset.mul_sum, drift_hess_sum hQ,
      mul_zero]

/-- `∑_m E[Δ_m(x) ∂_m ∂_a Δ_b(x)] = 0` for an increment `Δ = W_{u'} - W_u`, with integrable terms. -/
theorem IsCompNoise.sum_integral_mul_fderiv_fderiv (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {u u' : ℝ≥0} (hu : u ≤ u') (x : EuclideanSpace ℝ (Fin d))
    (a b : Fin d) :
    (∀ m, Integrable (fun ω => (W u' ω x - W u ω x) m *
      fderiv ℝ (fderiv ℝ (fun y => (W u' ω y - W u ω y) b)) x (EuclideanSpace.single m 1)
        (EuclideanSpace.single a 1)) P) ∧
    ∑ m, ∫ ω, (W u' ω x - W u ω x) m *
      fderiv ℝ (fderiv ℝ (fun y => (W u' ω y - W u ω y) b)) x (EuclideanSpace.single m 1)
        (EuclideanSpace.single a 1) ∂P = 0 := by
  let := hW.gaussian.isProbabilityMeasure
  have hI (m : Fin d) := hW.integral_iteratedFDeriv_increment_mul hQ hu 0 2 m b x x
    (fun j => Fin.elim0 j) ![EuclideanSpace.single m 1, EuclideanSpace.single a 1]
  simp only [iteratedFDeriv_zero_apply, iteratedFDeriv_two_apply, sub_self, smul_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hI
  refine ⟨fun m => ?_, ?_⟩
  · have := ((hW.gaussian_iteratedFDeriv_increment u u' 0 m x
      fun j => Fin.elim0 j).1.memLp_two).integrable_mul
      ((hW.gaussian_iteratedFDeriv_increment u u' 2 b x
        ![EuclideanSpace.single m 1, EuclideanSpace.single a 1]).1.memLp_two)
    simpa only [iteratedFDeriv_zero_apply, iteratedFDeriv_two_apply, Pi.mul_def,
      Matrix.cons_val_zero, Matrix.cons_val_one] using this
  · have hf (m : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun w => Q w m b) :=
      contDiff_pi.mp (contDiff_pi.mp hQ.contDiff m) b
    have hs := drift_hess_sum hQ a b
    simp only [drift_fderiv_apply (hf _)] at hs
    simp only [hI, intervalIntegral.integral_mul_const, ← Finset.mul_sum, hs, mul_zero]

end MatrixChaos
