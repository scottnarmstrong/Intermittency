module

public import MatrixChaos.Common.Euler.Moments.Second
public import MatrixChaos.Frozen.Defs.muI
public import MatrixChaos.Frozen.Defs.muS
public import MatrixChaos.Frozen.Defs.muOmega
public import MatrixChaos.Frozen.Defs.skewPart
public import MatrixChaos.Frozen.Defs.symTracelessPart
import MatrixChaos.Frozen.symTracelessPart_skewPart_spec
import MatrixChaos.Tensor.Algebra.Contract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Spectral decomposition of the Euler covariance contraction (§8). -/

public section

open Matrix
open scoped NNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {σS2 σΩ2 : ℝ}

private theorem theta_apply (M : Matrix (Fin d) (Fin d) ℝ) (i l : Fin d) :
    eulerTheta (isoTensor d σS2 σΩ2) M i l =
      ((lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * M.trace) * (1 : Matrix (Fin d) (Fin d) ℝ) i l +
        ((lambdaS d σS2 - lambdaOmega d σΩ2) / 2) * M l i -
          (lambdaS d σS2 / d) * M i l := by
  classical
  simp only [eulerTheta, Matrix.of_apply, isoTensor, sub_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Matrix.one_apply, Matrix.trace, Matrix.diag]
  simp only [mul_ite, mul_zero, mul_one, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hm : (∑ j : Fin d, ∑ k : Fin d,
      if j = l then if i = k then (lambdaS d σS2 - lambdaOmega d σΩ2) / 2 * M j k else 0 else 0) =
      (lambdaS d σS2 - lambdaOmega d σΩ2) / 2 * M l i := by
    calc
      _ = ∑ j : Fin d, if j = l then (lambdaS d σS2 - lambdaOmega d σΩ2) / 2 * M j i else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = l <;> simp [hj]
      _ = _ := by simp
  rw [hm]
  by_cases hil : i = l <;> simp [hil, Finset.mul_sum]

private theorem theta_one (hd : 2 ≤ d) :
    eulerTheta (isoTensor d σS2 σΩ2) (1 : Matrix (Fin d) (Fin d) ℝ) =
      muI σS2 σΩ2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  classical
  ext i l
  simp only [eulerTheta, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Tensor.sum_isoTensor_ijkj hd, tensorC, muI]

private theorem theta_sym (hd : 2 ≤ d) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : Mᵀ = M) (htr : M.trace = 0) :
    eulerTheta (isoTensor d σS2 σΩ2) M = muS d σS2 σΩ2 • M := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₀ : (d : ℝ) ≠ 0 := by positivity
  have h₁ : (d : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : (d : ℝ) + 2 ≠ 0 := by positivity
  ext i l
  have hs : M l i = M i l := congr_fun (congr_fun hM i) l
  rw [theta_apply, htr, hs, mul_zero, zero_mul, zero_add, Matrix.smul_apply, smul_eq_mul]
  unfold lambdaS lambdaOmega muS
  field_simp
  ring

private theorem theta_skew (hd : 2 ≤ d) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : Mᵀ = -M) :
    eulerTheta (isoTensor d σS2 σΩ2) M = muOmega d σS2 σΩ2 • M := by
  have hs (i l : Fin d) : M l i = -M i l := congr_fun (congr_fun hM i) l
  have htr : M.trace = 0 := by
    exact Finset.sum_eq_zero fun i _ => by
      change M i i = 0
      linarith [hs i i]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₀ : (d : ℝ) ≠ 0 := by positivity
  have h₁ : (d : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : (d : ℝ) + 2 ≠ 0 := by positivity
  ext i l
  rw [theta_apply, htr, hs, mul_zero, zero_mul, zero_add, Matrix.smul_apply, smul_eq_mul]
  unfold lambdaS lambdaOmega muOmega
  field_simp
  ring

private theorem theta_add (C : Fin d → Fin d → Fin d → Fin d → ℝ)
    (M N : Matrix (Fin d) (Fin d) ℝ) :
    eulerTheta C (M + N) = eulerTheta C M + eulerTheta C N := by
  ext i l
  simp only [eulerTheta, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private theorem theta_smul (C : Fin d → Fin d → Fin d → Fin d → ℝ)
    (c r : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    eulerTheta (fun i j k l => c * C i j k l) (r • M) = (c * r) • eulerTheta C M := by
  ext i l
  simp only [eulerTheta, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- On an eigenspace the moment recursion is the scalar product of the Euler factors. -/
private theorem secondMoment_eigen
    (C : Fin d → Fin d → Fin d → Fin d → ℝ) (δ : ℝ≥0 → ℝ≥0 → ℝ)
    (μ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (hM : eulerTheta C M = μ • M)
    (π : List ℝ≥0) (r : ℝ) :
    eulerSecondMoment (fun a b i j k l => δ a b * C i j k l) π (r • M) =
      (r * ((π.zip π.tail).map fun p => 1 + μ * δ p.1 p.2).prod) • M := by
  induction π generalizing r with
  | nil => simp
  | cons a π ih =>
    cases π with
    | nil => simp
    | cons b π =>
      rw [eulerSecondMoment_cons_cons, theta_smul, hM, smul_smul, ← add_smul, ih]
      congr 1
      simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.prod_cons]
      ring

private theorem secondMoment_add
    (C : ℝ≥0 → ℝ≥0 → Fin d → Fin d → Fin d → Fin d → ℝ)
    (π : List ℝ≥0) (M N : Matrix (Fin d) (Fin d) ℝ) :
    eulerSecondMoment C π (M + N) =
      eulerSecondMoment C π M + eulerSecondMoment C π N := by
  induction π generalizing M N with
  | nil => simp
  | cons a π ih =>
    cases π with
    | nil => simp
    | cons b π =>
      simp only [eulerSecondMoment_cons_cons, theta_add, add_add_add_comm M N, ih]

/-- The expected Euler sandwich separates into scalar, symmetric traceless and skew parts. -/
theorem sepSecondMoment_spectral (hd : 2 ≤ d) (δ : ℝ≥0 → ℝ≥0 → ℝ)
    (π : List ℝ≥0) (M : Matrix (Fin d) (Fin d) ℝ) :
    eulerSecondMoment (fun a b i j k l => δ a b * isoTensor d σS2 σΩ2 i j k l) π M =
      (M.trace / d * ((π.zip π.tail).map fun p => 1 + muI σS2 σΩ2 * δ p.1 p.2).prod) •
          (1 : Matrix (Fin d) (Fin d) ℝ) +
        ((π.zip π.tail).map fun p => 1 + muS d σS2 σΩ2 * δ p.1 p.2).prod • symTracelessPart M +
        ((π.zip π.tail).map fun p => 1 + muOmega d σS2 σΩ2 * δ p.1 p.2).prod • skewPart M := by
  obtain ⟨decomp, hsym, htr, hskew⟩ := (symTracelessPart_skewPart_spec hd M).1
  conv_lhs => rw [decomp]
  rw [secondMoment_add, secondMoment_add, secondMoment_eigen _ _ _ _ (theta_one hd)]
  have hs := secondMoment_eigen _ δ _ _ (theta_sym (σS2 := σS2) (σΩ2 := σΩ2) hd hsym htr) π 1
  have hw := secondMoment_eigen _ δ _ _ (theta_skew (σS2 := σS2) (σΩ2 := σΩ2) hd hskew) π 1
  simp only [one_smul, one_mul] at hs hw
  rw [hs, hw]

end MatrixChaos.Separable
