module

public import MatrixChaos.Angular.Polynomial
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! The diagonal Hessian of a power of the squared radius times a polynomial. -/

public section

open MvPolynomial ContinuousLinearMap Filter
open scoped BigOperators Topology

namespace MatrixChaos.Angular

variable {ι : Type*} [Fintype ι]

private noncomputable def dotLinear (x : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, x i • ContinuousLinearMap.proj i

private theorem dotLinear_apply (x v : ι → ℝ) : dotLinear x v = x ⬝ᵥ v := by
  simp only [dotLinear, sum_apply, smul_apply, proj_apply, smul_eq_mul, dotProduct]

private theorem hasFDerivAt_dotSelf (x : ι → ℝ) :
    HasFDerivAt (fun z => z ⬝ᵥ z) ((2 : ℝ) • dotLinear x) x := by
  let coordinate (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hd (i : ι) : HasFDerivAt (fun z : ι → ℝ => z i * z i)
      (x i • coordinate i + x i • coordinate i) x := by
    have hi := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) i x
    exact hi.fun_mul hi
  have hsum : HasFDerivAt (fun z : ι → ℝ => ∑ i, z i * z i)
      (∑ i, (x i • coordinate i + x i • coordinate i)) x :=
    HasFDerivAt.fun_sum fun i _ => hd i
  convert hsum using 1
  · rfl
  · ext v
    simp only [dotLinear, coordinate, smul_apply, sum_apply, proj_apply, add_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

private theorem hasFDerivAt_dotRight (v x : ι → ℝ) :
    HasFDerivAt (fun z => z ⬝ᵥ v) (dotLinear v) x := by
  have hv : (fun z => z ⬝ᵥ v) = dotLinear v := by
    funext z
    rw [dotLinear_apply, dotProduct_comm]
  rw [hv]
  exact (dotLinear v).hasFDerivAt

private theorem hasFDerivAt_dotSelf_rpow (a : ℝ) {x : ι → ℝ} (hx : x ⬝ᵥ x ≠ 0) :
    HasFDerivAt (fun z => (z ⬝ᵥ z) ^ a) ((2 * a * (x ⬝ᵥ x) ^ (a - 1)) • dotLinear x) x := by
  convert (hasFDerivAt_dotSelf x).rpow_const (p := a) (Or.inl hx) using 1
  rw [smul_smul]
  congr 1
  ring

private theorem fderiv_evalPolynomial_apply (Q : MvPolynomial ι ℝ) (x v : ι → ℝ) :
    fderiv ℝ (fun z => eval z Q) x v = ∑ i, eval x (pderiv i Q) * v i := by
  rw [(hasFDerivAt_evalPolynomial Q x).fderiv]
  simp only [sum_apply, smul_apply, proj_apply, smul_eq_mul]

private theorem differentiable_dotLinear : Differentiable ℝ (dotLinear : (ι → ℝ) → _) := by
  intro x
  unfold dotLinear
  exact DifferentiableAt.fun_sum fun i _ =>
    (hasFDerivAt_apply i x).differentiableAt.smul_const _

private theorem differentiable_fderiv_evalPolynomial (Q : MvPolynomial ι ℝ) :
    Differentiable ℝ (fderiv ℝ fun z => eval z Q) := by
  have h : (fderiv ℝ fun z => eval z Q) =
      fun x => ∑ i, eval x (pderiv i Q) • ContinuousLinearMap.proj i := by
    funext x
    exact (hasFDerivAt_evalPolynomial Q x).fderiv
  rw [h]
  intro x
  exact DifferentiableAt.fun_sum fun i _ =>
    (hasFDerivAt_evalPolynomial (pderiv i Q) x).differentiableAt.smul_const _

private theorem hasFDerivAt_evalPolynomial_dir (Q : MvPolynomial ι ℝ) (v x : ι → ℝ) :
    HasFDerivAt (fun z => ∑ i, eval z (pderiv i Q) * v i)
      (∑ i, v i • ∑ k, eval x (pderiv k (pderiv i Q)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k) x :=
  HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_evalPolynomial (pderiv i Q) x).mul_const (v i)

private theorem fderiv_radiusPow_mul_eval (a : ℝ) (Q : MvPolynomial ι ℝ)
    {x : ι → ℝ} (hx : x ⬝ᵥ x ≠ 0) :
    fderiv ℝ (fun z => (z ⬝ᵥ z) ^ a * eval z Q) x =
      (x ⬝ᵥ x) ^ a • fderiv ℝ (fun z => eval z Q) x +
        (eval x Q * (2 * a * (x ⬝ᵥ x) ^ (a - 1))) • dotLinear x := by
  rw [fderiv_fun_mul (hasFDerivAt_dotSelf_rpow a hx).differentiableAt
    (hasFDerivAt_evalPolynomial Q x).differentiableAt,
    (hasFDerivAt_dotSelf_rpow a hx).fderiv, smul_smul]

private theorem eventually_dotSelf_ne_zero {x : ι → ℝ} (hx : x ≠ 0) :
    ∀ᶠ z in 𝓝 x, z ⬝ᵥ z ≠ 0 :=
  (eventually_ne_nhds hx).mono fun _ hz => mt dotProduct_self_eq_zero.mp hz

private theorem differentiableAt_fderiv_radiusPow_mul_eval (a : ℝ) (Q : MvPolynomial ι ℝ)
    {x : ι → ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fderiv ℝ fun z => (z ⬝ᵥ z) ^ a * eval z Q) x := by
  have hn := mt dotProduct_self_eq_zero.mp hx
  refine (((hasFDerivAt_dotSelf_rpow a hn).differentiableAt.smul
    (differentiable_fderiv_evalPolynomial Q x)).add
    (((hasFDerivAt_evalPolynomial Q x).differentiableAt.mul
      ((hasFDerivAt_dotSelf_rpow (a - 1) hn).differentiableAt.const_mul (2 * a))).smul
      (differentiable_dotLinear x))).congr_of_eventuallyEq ?_
  exact (eventually_dotSelf_ne_zero hx).mono fun z hz => fderiv_radiusPow_mul_eval a Q hz

/-- Twice differentiating a radial power times a polynomial in the same fixed direction. -/
theorem hessian_radiusPow_mul_eval (a : ℝ) (Q : MvPolynomial ι ℝ) {x : ι → ℝ} (hx : x ≠ 0)
    (v : ι → ℝ) :
    fderiv ℝ (fderiv ℝ fun z : ι → ℝ => (z ⬝ᵥ z) ^ a * eval z Q) x v v =
      (x ⬝ᵥ x) ^ a * (∑ i, ∑ k, eval x (pderiv k (pderiv i Q)) * v k * v i) +
      4 * a * (x ⬝ᵥ x) ^ (a - 1) * (x ⬝ᵥ v) * (∑ i, eval x (pderiv i Q) * v i) +
      (4 * a * (a - 1) * (x ⬝ᵥ x) ^ (a - 2) * (x ⬝ᵥ v) ^ 2 +
        2 * a * (x ⬝ᵥ x) ^ (a - 1) * (v ⬝ᵥ v)) * eval x Q := by
  let g : (ι → ℝ) → ℝ := fun z => (z ⬝ᵥ z) ^ a * eval z Q
  have hd := differentiableAt_fderiv_radiusPow_mul_eval a Q hx
  let ev : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hcomp := (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  change fderiv ℝ (fun z => fderiv ℝ g z v) x = ev.comp (fderiv ℝ (fderiv ℝ g) x) at hcomp
  have heq : (fun z => fderiv ℝ g z v) =ᶠ[𝓝 x]
      (fun z => (z ⬝ᵥ z) ^ a * (∑ i, eval z (pderiv i Q) * v i) +
        eval z Q * (2 * a * (z ⬝ᵥ z) ^ (a - 1)) * (z ⬝ᵥ v)) := by
    filter_upwards [eventually_dotSelf_ne_zero hx] with z hz
    dsimp only [g]
    rw [fderiv_radiusPow_mul_eval a Q hz]
    simp only [add_apply, smul_apply, smul_eq_mul, fderiv_evalPolynomial_apply, dotLinear_apply]
  have hn := mt dotProduct_self_eq_zero.mp hx
  have hdir := (((hasFDerivAt_dotSelf_rpow a hn).fun_mul (hasFDerivAt_evalPolynomial_dir Q v x)).fun_add
    (((hasFDerivAt_evalPolynomial Q x).fun_mul
      ((hasFDerivAt_dotSelf_rpow (a - 1) hn).const_mul (2 * a))).fun_mul
      (hasFDerivAt_dotRight v x))).fderiv
  change fderiv ℝ (fderiv ℝ g) x v v = _
  rw [← show (ev.comp (fderiv ℝ (fderiv ℝ g) x)) v = fderiv ℝ (fderiv ℝ g) x v v from rfl,
    ← hcomp, heq.fderiv_eq, hdir]
  simp only [add_apply, smul_apply, smul_eq_mul, sum_apply, proj_apply, dotLinear_apply]
  simp_rw [← Finset.sum_mul]
  simp_rw [mul_comm (v _) (∑ _, _)]
  rw [show a - 1 - 1 = a - 2 by ring]
  ring

end MatrixChaos.Angular
