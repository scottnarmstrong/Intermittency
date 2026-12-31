module

public import MatrixChaos.Frozen.Defs.frob
public import MatrixChaos.Frozen.Defs.jacobian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Integration by parts against the Jacobian of a `C¹` map

`sections/07-pf-composition.tex:8-13`: for `Y : ℝ^d → ℝ^d` of class `C¹` and a matrix field `Φ` of class `C¹`
with compact support, `∫ Φ : (DY)ᵀ = -∫ (div Φ) · Y`, where `(div Φ)_j = ∑_i ∂_i Φ_ij`.
-/

public section

open MeasureTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- The `(i, j)` entry of `(DY)ᵀ`, `∂_i Y_j`, is the derivative of the `j`-th component of `Y`. -/
theorem jacobian_apply_of_differentiableAt {Y : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hY : DifferentiableAt ℝ Y x) (i j : Fin d) :
    jacobian Y x j i = fderiv ℝ (fun y => Y y j) x (EuclideanSpace.single i 1) := by
  have := (hasFDerivAt_pi'.1 hY.hasFDerivAt j).fderiv
  simp [jacobian, this]

private theorem ibp_coord {f h : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport f) (i : Fin d) :
    ∫ x, f x * fderiv ℝ h x (EuclideanSpace.single i 1) =
      -∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) * h x := by
  have hf' : Continuous fun x => fderiv ℝ f x (EuclideanSpace.single i 1) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hh' : Continuous fun x => fderiv ℝ h x (EuclideanSpace.single i 1) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => (hf.differentiable one_ne_zero) x) (fun x _ => (hh.differentiable one_ne_zero) x)
  · exact (hf'.mul hh.continuous).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ _).mul_right)
  · exact (hf.continuous.mul hh').integrable_of_hasCompactSupport hc.mul_right
  · exact (hf.continuous.mul hh.continuous).integrable_of_hasCompactSupport hc.mul_right

/-- **Integration by parts** `∫ Φ : (DY)ᵀ = -∫ (div Φ) · Y` for `Y` of class `C¹` and a matrix field
`Φ` of class `C¹` with compact support. -/
theorem integral_frob_jacobian_transpose {Y : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hY : ContDiff ℝ 1 Y) {Φ : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : ∀ i j, ContDiff ℝ 1 (Φ i j)) (hc : ∀ i j, HasCompactSupport (Φ i j)) :
    ∫ x, frob (Matrix.of fun i j => Φ i j x) (jacobian Y x)ᵀ =
      -∫ x, ∑ j, (jacobian (fun z i => Φ i j z) x).trace * Y x j := by
  have hYj : ∀ j, ContDiff ℝ 1 fun y => Y y j := fun j => (contDiff_pi.1 hY) j
  have hint : ∀ i j, Integrable fun x => Φ i j x * fderiv ℝ (fun y => Y y j) x
      (EuclideanSpace.single i 1) := fun i j =>
    ((hΦ i j).continuous.mul (((hYj j).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hc i j).mul_right
  have hint' : ∀ i j, Integrable fun x => fderiv ℝ (Φ i j) x (EuclideanSpace.single i 1) * Y x j :=
    fun i j => ((((hΦ i j).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hYj j).continuous).integrable_of_hasCompactSupport ((hc i j).fderiv_apply ℝ _).mul_right
  have e1 : ∀ x, frob (Matrix.of fun i j => Φ i j x) (jacobian Y x)ᵀ =
      ∑ i, ∑ j, Φ i j x * fderiv ℝ (fun y => Y y j) x (EuclideanSpace.single i 1) := by
    intro x
    simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, jacobian_apply_of_differentiableAt (hY.differentiable one_ne_zero x)]
    rw [Finset.sum_comm]
  have e2 : ∀ x, ∑ j, (jacobian (fun z i => Φ i j z) x).trace * Y x j =
      ∑ i, ∑ j, fderiv ℝ (Φ i j) x (EuclideanSpace.single i 1) * Y x j := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (· * Y x j) (jacobian_apply_of_differentiableAt (Y := fun z i => Φ i j z)
      (differentiableAt_pi.2 fun i => (hΦ i j).differentiable one_ne_zero x) i i)
  simp_rw [e1, e2]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint' i j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j, integral_finsetSum _ fun j _ => hint' i j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => ibp_coord (hΦ i j) (hYj j) (hc i j) i

end MatrixChaos
