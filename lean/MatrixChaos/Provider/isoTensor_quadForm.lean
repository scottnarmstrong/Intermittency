module

public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.symTracelessPart
public import MatrixChaos.Frozen.Defs.skewPart
public import MatrixChaos.Frozen.Defs.lambdaS
public import MatrixChaos.Frozen.Defs.lambdaOmega
public import MatrixChaos.Frozen.Defs.isoTensor

/-! Proof of `MatrixChaos.isoTensor_quadForm`. -/

public section

namespace MatrixChaos.Provider

variable {d : ℕ}

private lemma isoTensor_frobNorm_sq (N : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm N ^ 2 = ∑ i, ∑ j, N i j ^ 2 := by
  have h : frob N N = ∑ i, ∑ j, N i j ^ 2 := by
    simp only [frob, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  rw [frobNorm, h, Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem isoTensor_quadForm (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (_hS : 0 ≤ σS2) (_hΩ : 0 ≤ σΩ2)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, M i j * M k l * isoTensor d σS2 σΩ2 i j k l =
      lambdaS d σS2 * frobNorm (symTracelessPart M) ^ 2
        + lambdaOmega d σΩ2 * frobNorm (skewPart M) ^ 2 := by
  have h0 : (d : ℝ) ≠ 0 := by positivity
  set α := (lambdaS d σS2 + lambdaOmega d σΩ2) / 2 with hα
  set β := (lambdaS d σS2 - lambdaOmega d σΩ2) / 2 with hβ
  set γ := lambdaS d σS2 / d with hγ
  set A := ∑ i, ∑ j, M i j ^ 2 with hA
  set B := ∑ i, ∑ j, M i j * M j i with hB
  set t := M.trace with ht
  -- the left side, one Kronecker pattern at a time
  have hkl : ∀ i j, ∑ k, ∑ l, M i j * M k l * isoTensor d σS2 σΩ2 i j k l =
      α * M i j ^ 2 + β * (M i j * M j i) - γ * t * (if i = j then M i j else 0) := by
    intro i j
    simp only [isoTensor, ← hα, ← hβ, ← hγ, mul_add, mul_sub, mul_ite, mul_one,
      mul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, ite_true]
    split_ifs
    · simp only [ht, Matrix.trace, Matrix.diag_apply, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    · ring
  have hL : ∑ i, ∑ j, ∑ k, ∑ l, M i j * M k l * isoTensor d σS2 σΩ2 i j k l =
      α * A + β * B - γ * t ^ 2 := by
    simp only [hkl, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← hA, ← hB]
    rw [show ∑ i, M i i = t from rfl]
    ring
  -- the two squared norms
  have hswap : ∑ i, ∑ j, M j i ^ 2 = A := Finset.sum_comm
  have hΩsq : frobNorm (skewPart M) ^ 2 = (A - B) / 2 := by
    have h : ∀ i j, skewPart M i j ^ 2 =
        1 / 4 * M i j ^ 2 + 1 / 4 * M j i ^ 2 - 1 / 2 * (M i j * M j i) := by
      intro i j
      simp [skewPart]
      ring
    simp only [isoTensor_frobNorm_sq, h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hswap, ← hA, ← hB]
    ring
  have hSsq : frobNorm (symTracelessPart M) ^ 2 = (A + B) / 2 - t ^ 2 / d := by
    have h : ∀ i j, symTracelessPart M i j ^ 2 =
        1 / 4 * M i j ^ 2 + 1 / 4 * M j i ^ 2 + 1 / 2 * (M i j * M j i)
          - (if i = j then 2 * (t / d) * M i i - (t / d) ^ 2 else 0) := by
      intro i j
      rcases eq_or_ne i j with rfl | hij
      · simp [symTracelessPart, ← ht]
        ring
      · simp [symTracelessPart, hij]
        ring
    simp only [isoTensor_frobNorm_sq, h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, hswap, ← hA, ← hB,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ i, M i i = t from rfl]
    field_simp
    ring
  rw [hL, hΩsq, hSsq, hα, hβ, hγ]
  ring

end MatrixChaos.Provider
