module

public import MatrixChaos.Common.Gaussian.Law
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.L2Space

/-! # Isotropic covariance tensors

Positivity and covariance under conjugation and transposition follow from the three
Kronecker terms in the isotropic tensor of `01-statements.tex:22`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace MatrixChaos.Gaussian

variable {d : ℕ} {σS2 σΩ2 : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- The contraction of two matrices against the isotropic tensor. -/
theorem sum_mul_isoTensor (M N : Matrix (Fin d) (Fin d) ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, M i j * N k l * isoTensor d σS2 σΩ2 i j k l) =
      (lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * (∑ i, ∑ j, M i j * N i j) +
      (lambdaS d σS2 - lambdaOmega d σΩ2) / 2 * (∑ i, ∑ j, M i j * N j i) -
      lambdaS d σS2 / d * (∑ i, M i i) * (∑ k, N k k) := by
  classical
  have hh (i j k l : Fin d) : M i j * N k l * isoTensor d σS2 σΩ2 i j k l =
      (if i = k then if j = l then
        (lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * (M i j * N k l) else 0 else 0) +
      (if j = k then if i = l then
        (lambdaS d σS2 - lambdaOmega d σΩ2) / 2 * (M i j * N k l) else 0 else 0) -
      (if i = j then if k = l then
        lambdaS d σS2 / d * (M i j * N k l) else 0 else 0) := by
    simp only [isoTensor, mul_sub, mul_add]
    congr 1
    · congr 1
      · by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, mul_assoc, mul_comm]
      · by_cases hil : i = l <;> by_cases hjk : j = k <;> simp [hil, hjk, mul_assoc, mul_comm]
    · by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl, mul_assoc, mul_comm]
  simp_rw [hh, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, Finset.mul_sum]
    · simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, Finset.mul_sum]
  · simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

/-- Under the sign conditions of Lemma 2.2, the isotropic tensor is a covariance tensor. -/
theorem isCovTensor_isoTensor (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) :
    IsCovTensor (isoTensor d σS2 σΩ2) := by
  constructor
  · intro i j k l
    simp only [isoTensor, eq_comm]
    ring
  · intro M
    have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hdone : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have hLambdaS : 0 ≤ lambdaS d σS2 := by
      unfold lambdaS
      exact div_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hdone) (by positivity))
    have hLambdaOmega : 0 ≤ lambdaOmega d σΩ2 := by
      unfold lambdaOmega
      exact div_nonneg (by positivity) (sub_nonneg.mpr hdone)
    have hdiag : (∑ i, M i i) ^ 2 ≤ (d : ℝ) *
        ∑ i, ∑ j, ((M i j + M j i) / 2) ^ 2 := by
      calc
        (∑ i, M i i) ^ 2 ≤ (d : ℝ) * ∑ i, M i i ^ 2 := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun _ : Fin d => (1 : ℝ)) (fun i => M i i)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hdpos.le
          apply Finset.sum_le_sum
          intro i _
          calc
            M i i ^ 2 = ((M i i + M i i) / 2) ^ 2 := by ring
            _ ≤ _ := Finset.single_le_sum (f := fun j => ((M i j + M j i) / 2) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hplus : (∑ i, ∑ j, ((M i j + M j i) / 2) ^ 2) =
        ((∑ i, ∑ j, M i j * M i j) + ∑ i, ∑ j, M i j * M j i) / 2 := by
      have hentry (i j : Fin d) : ((M i j + M j i) / 2) ^ 2 =
          (1 / 4 : ℝ) * (M i j * M i j) + (1 / 2 : ℝ) * (M i j * M j i) +
            (1 / 4 : ℝ) * (M j i * M j i) := by ring
      simp_rw [hentry, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j => M j i * M j i)]
      ring
    have hminus : (∑ i, ∑ j, ((M i j - M j i) / 2) ^ 2) =
        ((∑ i, ∑ j, M i j * M i j) - ∑ i, ∑ j, M i j * M j i) / 2 := by
      have hentry (i j : Fin d) : ((M i j - M j i) / 2) ^ 2 =
          (1 / 4 : ℝ) * (M i j * M i j) - (1 / 2 : ℝ) * (M i j * M j i) +
            (1 / 4 : ℝ) * (M j i * M j i) := by ring
      simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j => M j i * M j i)]
      ring
    rw [sum_mul_isoTensor]
    calc
      _ = lambdaS d σS2 * ((∑ i, ∑ j, ((M i j + M j i) / 2) ^ 2) -
            (∑ i, M i i) ^ 2 / d) +
          lambdaOmega d σΩ2 * ∑ i, ∑ j, ((M i j - M j i) / 2) ^ 2 := by
        rw [hplus, hminus]
        ring
      _ ≥ 0 := add_nonneg
        (mul_nonneg hLambdaS (sub_nonneg.mpr ((div_le_iff₀ hdpos).2 (by simpa only [mul_comm] using hdiag))))
        (mul_nonneg hLambdaOmega (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The covariance of a centred matrix with isotropic covariance is unchanged by transpose. -/
theorem _root_.MatrixChaos.HasCov.transpose_isoTensor (_hd : 2 ≤ d)
    (hG : HasCov P G (isoTensor d σS2 σΩ2)) :
    HasCov P (fun ω => (G ω)ᵀ) (isoTensor d σS2 σΩ2) := by
  refine ⟨fun i j => hG.1 j i, ?_⟩
  funext i j k l
  have h := congrFun (congrFun (congrFun (congrFun hG.2 j) i) l) k
  change covTensor P G j i l k = _
  rw [h]
  simp only [isoTensor, eq_comm]
  ring

private theorem sum_rankOne_pair (R : Matrix (Fin d) (Fin d) ℝ) (i j k l : Fin d) :
    (∑ a, ∑ b, (R i a * R j b) * (R k a * R l b)) = (R * Rᵀ) i k * (R * Rᵀ) j l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Orthogonal conjugation preserves the covariance of a centred matrix with isotropic covariance. -/
theorem _root_.MatrixChaos.HasCov.conj_isoTensor [IsFiniteMeasure P] (_hd : 2 ≤ d) {σS2 σΩ2 : ℝ}
    (hG : HasCov P G (isoTensor d σS2 σΩ2)) {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    HasCov P (fun ω => R * G ω * Rᵀ) (isoTensor d σS2 σΩ2) := by
  let B (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b => R i a * R j b
  let g (i j : Fin d) (p : Fin d × Fin d) (ω : Ω) := B i j p.1 p.2 * G ω p.1 p.2
  have entry (i j : Fin d) (ω : Ω) : (R * G ω * Rᵀ) i j = ∑ p, g i j p ω := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm (f := fun b a => R i a * G ω a b * R j b)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change R i a * G ω a b * R j b = (R i a * R j b) * G ω a b
    ring
  have hg (i j : Fin d) (p : Fin d × Fin d) : MemLp (g i j p) 2 P :=
    (hG.1 p.1 p.2).1.const_mul _
  have hm (i j : Fin d) (p : Fin d × Fin d) : ∫ ω, g i j p ω ∂P = 0 := by
    dsimp only [g]
    rw [integral_const_mul, (hG.1 p.1 p.2).2, mul_zero]
  constructor
  · intro i j
    simp_rw [entry]
    refine ⟨memLp_finsetSum _ (fun p _ => hg i j p), ?_⟩
    rw [integral_finsetSum _ (fun p _ => (hg i j p).integrable (by norm_num))]
    simp only [hm, Finset.sum_const_zero]
  · funext i j k l
    change (∫ ω, (R * G ω * Rᵀ) i j * (R * G ω * Rᵀ) k l ∂P) = _
    have hint (p q : Fin d × Fin d) : Integrable (fun ω => g i j p ω * g k l q ω) P :=
      (hg i j p).integrable_mul (hg k l q)
    have hmoment (p q : Fin d × Fin d) : ∫ ω, g i j p ω * g k l q ω ∂P =
        B i j p.1 p.2 * B k l q.1 q.2 * isoTensor d σS2 σΩ2 p.1 p.2 q.1 q.2 := by
      calc
        _ = ∫ ω, (B i j p.1 p.2 * B k l q.1 q.2) * (G ω p.1 p.2 * G ω q.1 q.2) ∂P := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun ω => by dsimp only [g]; ring
        _ = _ := by
          rw [integral_const_mul]
          exact congrArg ((B i j p.1 p.2 * B k l q.1 q.2) * ·)
            (congrFun (congrFun (congrFun (congrFun hG.2 p.1) p.2) q.1) q.2)
    simp_rw [entry, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hint p q))]
    simp_rw [integral_finsetSum _ (fun q _ => hint _ q), hmoment, Fintype.sum_prod_type]
    rw [sum_mul_isoTensor]
    have hdot (i j : Fin d) : (∑ a, B i j a a) = (R * Rᵀ) i j := rfl
    have hpair (i j k l : Fin d) :
        (∑ a, ∑ b, B i j a b * B k l a b) = (R * Rᵀ) i k * (R * Rᵀ) j l :=
      sum_rankOne_pair R i j k l
    have hflip : (∑ a, ∑ b, B i j a b * B k l b a) = ∑ a, ∑ b, B i j a b * B l k a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      change R i a * R j b * (R k b * R l a) = R i a * R j b * (R l a * R k b)
      rw [mul_comm (R k b) (R l a)]
    rw [hflip, hpair, hpair, hdot, hdot, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hR]
    simp only [Matrix.one_apply, isoTensor]
    ring

end MatrixChaos.Gaussian
