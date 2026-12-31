module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Fréchet derivatives and scaling of multivariate polynomial evaluations. -/

public section

open MvPolynomial ContinuousLinearMap
open scoped BigOperators

namespace MatrixChaos.Angular

variable {ι : Type*} [Fintype ι]

/-- The derivative of polynomial evaluation has the formal partial derivatives as coefficients. -/
theorem hasFDerivAt_evalPolynomial (Q : MvPolynomial ι ℝ) (x : ι → ℝ) :
    HasFDerivAt (fun z => eval z Q)
      (∑ i, eval x (pderiv i Q) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) x := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simpa only [eval_C, pderiv_C, map_zero, zero_smul, Finset.sum_const_zero] using
      (hasFDerivAt_const (𝕜 := ℝ) a x)
  | add Q R hQ hR =>
    simpa only [map_add, add_smul, Finset.sum_add_distrib, Pi.add_def] using hQ.add hR
  | mul_X Q k hQ =>
    convert hQ.mul (hasFDerivAt_apply k x) using 1
    · funext z
      simp only [map_mul, eval_X, Pi.mul_apply]
    · ext v
      simp only [pderiv_mul, map_add, map_mul, eval_X, sum_apply,
        add_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.proj_apply, add_mul, Finset.sum_add_distrib]
      have hX (i : ι) : eval x (pderiv i (X k)) = if i = k then 1 else 0 := by
        by_cases hik : i = k
        · subst i
          simp
        · simp [hik, pderiv_X_of_ne (Ne.symm hik)]
      simp_rw [hX, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      rw [add_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring

omit [Fintype ι] in
/-- Scaling the argument of a homogeneous polynomial scales its value by the corresponding power. -/
theorem eval_smul_homogeneous {Q : MvPolynomial ι ℝ} {j : ℕ} (hQ : Q.IsHomogeneous j)
    (r : ℝ) (x : ι → ℝ) :
    eval (r • x) Q = r ^ j * eval x Q := by
  classical
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  simp only [map_sum, eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← hQ.degree_eq_sum_deg_support hm]
  ring

end MatrixChaos.Angular
