module

public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.jacobian
import MatrixChaos.Composition.Cocycle.DivFree
import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Composition.Instance.Covariance
import MatrixChaos.Composition.Instance.Kernel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Quadratic jet identities of the composition noise

At each point, the Jacobian `J` of an increment of the composition noise satisfies
`E[(tr J)²] = 0` (as `div W = 0`) and `E[tr(J²)] = 0` (by symmetry of second derivatives of `Q`),
the two facts behind `det Dφ = 1` (`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The covariance of two first derivatives of an increment at one point. -/
private theorem noise_integral_fderiv_mul (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    {u u' : ℝ≥0} (hu : u ≤ u') (y v w : EuclideanSpace ℝ (Fin d)) (i k : Fin d) :
    ∫ ω, fderiv ℝ (fun z => (W u' ω z - W u ω z) i) y v *
        fderiv ℝ (fun z => (W u' ω z - W u ω z) k) y w ∂P =
      -((u' - u : ℝ≥0) : ℝ) *
        fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i k) z v) 0 w := by
  have h := hW.integral_iteratedFDeriv_increment_mul hQ hu 1 1 i k y y (fun _ => v) (fun _ => w)
  simp only [iteratedFDeriv_one_apply, sub_self, smul_zero, pow_one] at h
  rw [h]
  have : ∀ r : ℝ, Real.exp (-2 * r) * Real.exp r * -Real.exp r = -1 := fun r => by
    rw [mul_neg, ← Real.exp_add, ← Real.exp_add, neg_eq_iff_eq_neg, neg_neg]
    ring_nf
    exact Real.exp_zero
  simp only [this, intervalIntegral.integral_mul_const, intervalIntegral.integral_const,
    NNReal.coe_sub hu, smul_eq_mul]
  ring

private theorem noise_fderiv_apply {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f y) (v : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : fderiv ℝ (fun z => f z i) y v = fderiv ℝ f y v i :=
  congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => L v)
    (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp y
      hf.hasFDerivAt).fderiv :)

private theorem noise_jacobian_apply (hW : IsCompNoise P W Q) (u u' : ℝ≥0) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    jacobian (fun z => ((W u' ω z - W u ω z : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ)) y i j =
      fderiv ℝ (fun z => (W u' ω z - W u ω z) i) y (EuclideanSpace.single j 1) := by
  have hf : DifferentiableAt ℝ (fun z => W u' ω z - W u ω z) y :=
    (((hW.smooth u' ω).sub (hW.smooth u ω)).differentiable (by simp)) y
  rw [noise_fderiv_apply hf, jacobian_eq_toMatrix_fderiv, LinearMap.toMatrix_apply]
  simp

private theorem noise_second_deriv_comm (hQ : IsIsotropicDivFreeCov Q) (i k : Fin d)
    (v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i k) z v) 0 w =
      fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i k) z w) 0 v := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun z => Q z i k) :=
    contDiff_pi.mp (contDiff_pi.mp hQ.contDiff i) k
  have hd : DifferentiableAt ℝ (fderiv ℝ fun z => Q z i k) 0 :=
    ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) 0
  have e (a : EuclideanSpace ℝ (Fin d)) : fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i k) z a) 0 =
      (fderiv ℝ (fderiv ℝ fun z => Q z i k) 0).flip a := by
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  rw [e, e]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) w v

private theorem noise_sum_second_deriv (hQ : IsIsotropicDivFreeCov Q) (k : Fin d) :
    ∑ i, fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i k) z (EuclideanSpace.single i 1)) 0
      (EuclideanSpace.single k 1) = 0 := by
  have hf (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun z => Q z i k) :=
    contDiff_pi.mp (contDiff_pi.mp hQ.contDiff i) k
  have hd (i : Fin d) : Differentiable ℝ (fun z => fderiv ℝ (fun z' => Q z' i k) z
      (EuclideanSpace.single i 1)) := fun z =>
    ((((hf i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable
      (by simp)) z
  have h := fderiv_fun_sum (u := Finset.univ) (x := (0 : EuclideanSpace ℝ (Fin d)))
    (A := fun i z => fderiv ℝ (fun z' => Q z' i k) z (EuclideanSpace.single i 1))
    fun i _ => (hd i) 0
  have h0 : (fun z : EuclideanSpace ℝ (Fin d) => ∑ i, fderiv ℝ (fun z' => Q z' i k) z
      (EuclideanSpace.single i 1)) = fun _ => 0 := funext fun z => hQ.sum_fderiv_eq_zero z k
  rw [h0, fderiv_fun_const] at h
  have h' := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) h
  simpa only [Pi.zero_apply, _root_.sum_apply, _root_.zero_apply]
    using h'.symm

private theorem noise_integrable_mul (hW : IsCompNoise P W Q) (u u' : ℝ≥0)
    (y v w : EuclideanSpace ℝ (Fin d)) (i k : Fin d) :
    Integrable (fun ω => fderiv ℝ (fun z => (W u' ω z - W u ω z) i) y v *
      fderiv ℝ (fun z => (W u' ω z - W u ω z) k) y w) P := by
  have := hW.gaussian.isProbabilityMeasure
  have h (j : Fin d) (a : EuclideanSpace ℝ (Fin d)) :=
    (hW.gaussian_iteratedFDeriv_increment u u' 1 j y (fun _ => a)).1.memLp_two
  simpa only [iteratedFDeriv_one_apply, Pi.mul_def] using (h i v).integrable_mul (h k w)

/-- `E[(tr J)²] = 0` for the Jacobian `J` of an increment of the noise at a point. -/
theorem IsCompNoise.integral_trace_jacobian_sq (hW : IsCompNoise P W Q)
    (hQ : IsIsotropicDivFreeCov Q) {u u' : ℝ≥0} (hu : u ≤ u') (y : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (trace (jacobian (fun z => ((W u' ω z - W u ω z : EuclideanSpace ℝ (Fin d)) :
      Fin d → ℝ)) y)) ^ 2 ∂P = 0 := by
  simp only [trace, diag, noise_jacobian_apply hW, sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => noise_integrable_mul hW u u' _ _ _ i k]
  simp only [integral_finsetSum _ fun k _ => noise_integrable_mul hW u u' _ _ _ _ k,
    noise_integral_fderiv_mul hW hQ hu]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, noise_sum_second_deriv hQ, mul_zero, Finset.sum_const_zero]

/-- `E[tr(J²)] = 0` for the Jacobian `J` of an increment of the noise at a point. -/
theorem IsCompNoise.integral_trace_jacobian_mul_self (hW : IsCompNoise P W Q)
    (hQ : IsIsotropicDivFreeCov Q) {u u' : ℝ≥0} (hu : u ≤ u') (y : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, trace (jacobian (fun z => ((W u' ω z - W u ω z : EuclideanSpace ℝ (Fin d)) :
      Fin d → ℝ)) y * jacobian (fun z => ((W u' ω z - W u ω z : EuclideanSpace ℝ (Fin d)) :
      Fin d → ℝ)) y) ∂P = 0 := by
  simp only [trace, diag, mul_apply, noise_jacobian_apply hW]
  have hK (i j : Fin d) : fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i j) z
        (EuclideanSpace.single j 1)) 0 (EuclideanSpace.single i 1) =
      fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i j) z (EuclideanSpace.single i 1)) 0
        (EuclideanSpace.single j 1) := noise_second_deriv_comm hQ i j _ _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => noise_integrable_mul hW u u' _ _ _ i k]
  simp only [integral_finsetSum _ fun k _ => noise_integrable_mul hW u u' _ _ _ _ k,
    noise_integral_fderiv_mul hW hQ hu, hK]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, noise_sum_second_deriv hQ, mul_zero, Finset.sum_const_zero]

omit [MeasurableSpace Ω] in
/-- The increment Jacobian of the negated noise is minus the one of the noise. -/
private theorem noise_jacobian_neg (u u' : ℝ≥0) (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) :
    jacobian (fun z => ((-W u' ω z - -W u ω z : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ)) y =
      -jacobian (fun z => ((W u' ω z - W u ω z : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ)) y := by
  have e : (fun z => ((-W u' ω z - -W u ω z : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ)) =
      fun z => -((W u' ω z - W u ω z : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) := by
    funext z
    ext i
    simp only [PiLp.sub_apply, PiLp.neg_apply, WithLp.ofLp_sub, Pi.sub_apply,
      Pi.neg_apply]
    ring
  ext i j
  rw [e]
  simp only [jacobian, Matrix.of_apply, Matrix.neg_apply, fderiv_fun_neg, _root_.neg_apply,
    Pi.neg_apply]

/-- The Jacobian of an increment of the noise is traceless at a point, almost surely. -/
theorem IsCompNoise.ae_trace_jacobian_neg (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    {u u' : ℝ≥0} (hu : u ≤ u') (y : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, trace (jacobian (fun z => ((-W u' ω z - -W u ω z : EuclideanSpace ℝ (Fin d)) :
      Fin d → ℝ)) y) = 0 := by
  have hI : Integrable (fun ω => (trace (jacobian (fun z => ((W u' ω z - W u ω z :
      EuclideanSpace ℝ (Fin d)) : Fin d → ℝ)) y)) ^ 2) P := by
    simp only [trace, diag, noise_jacobian_apply hW, sq, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      noise_integrable_mul hW u u' _ _ _ i k
  have h0 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hI).1
    (hW.integral_trace_jacobian_sq hQ hu y)
  filter_upwards [h0] with ω hω
  rw [noise_jacobian_neg, trace_neg, neg_eq_zero]
  exact pow_eq_zero_iff two_ne_zero |>.1 hω

/-- `E[tr(J²)] = 0` for the Jacobian `J` of an increment of the negated noise at a point. -/
theorem IsCompNoise.integral_trace_jacobian_neg_mul_self (hW : IsCompNoise P W Q)
    (hQ : IsIsotropicDivFreeCov Q) {u u' : ℝ≥0} (hu : u ≤ u') (y : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, trace (jacobian (fun z => ((-W u' ω z - -W u ω z : EuclideanSpace ℝ (Fin d)) :
      Fin d → ℝ)) y * jacobian (fun z => ((-W u' ω z - -W u ω z : EuclideanSpace ℝ (Fin d)) :
      Fin d → ℝ)) y) ∂P = 0 := by
  simp only [noise_jacobian_neg, neg_mul_neg]
  exact hW.integral_trace_jacobian_mul_self hQ hu y

end MatrixChaos
