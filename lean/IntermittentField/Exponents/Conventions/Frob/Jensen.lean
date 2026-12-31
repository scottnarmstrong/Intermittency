module

public import AnomalousScaling.Frozen.Defs.rotCube
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.MeanInequalities

/-!
# The group Jensen step of (e.ex.frob) (08:30-34)

For `ι = (cyclic shifts) × (sign patterns)` and the signed permutation matrices `R_ι`, the average of
`(R_ι e')(R_ι e')ᵗ` is `d⁻¹ Id` for a unit vector `e'`, so by the power-mean inequality
`|B|_F^p ≤ d^{p/2} avg_ι |Bᵗ R_ι e'|^p`.
-/

public section

open Homogenization Homogenization.Book.Ch02 Finset

namespace IntermittentField

variable {d : ℕ}

private def sg (b : Bool) : ℝ := if b then 1 else -1

private theorem sum_sg_mul {j j' : Fin d} (h : j ≠ j') :
    ∑ t : Fin d → Bool, sg (t j) * sg (t j') = 0 := by
  let φ : (Fin d → Bool) → (Fin d → Bool) := fun t ↦ Function.update t j (!t j)
  have hφ : Function.Involutive φ := fun t ↦ by
    funext i
    by_cases hi : i = j <;> simp [φ, hi]
  have h1 := Equiv.sum_comp (Function.Involutive.toPerm φ hφ) (fun t ↦ sg (t j) * sg (t j'))
  have h2 : ∀ t, sg ((Function.Involutive.toPerm φ hφ) t j) * sg ((Function.Involutive.toPerm φ hφ) t j') = - (sg (t j) * sg (t j')) := fun t ↦ by
    change sg (Function.update t j (!t j) j) * sg (Function.update t j (!t j) j') = _
    rw [Function.update_self, Function.update_of_ne h.symm]
    cases t j <;> cases t j' <;> simp [sg]
  simp only [h2, sum_neg_distrib] at h1
  linarith

private theorem sum_sq_sg (a : Fin d → ℝ) :
    ∑ t : Fin d → Bool, (∑ j, sg (t j) * a j) ^ 2 = 2 ^ d * ∑ j, a j ^ 2 := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm, sum_eq_single j]
  · have : ∀ t : Fin d → Bool, sg (t j) * a j * (sg (t j) * a j) = a j * a j := fun t ↦ by
      cases t j <;> simp [sg]
    simp [this, Finset.sum_const, card_univ]
  · intro j' _ hj'
    have : ∀ t : Fin d → Bool, sg (t j) * a j * (sg (t j') * a j') =
        (sg (t j) * sg (t j')) * (a j * a j') := fun t ↦ by ring
    simp_rw [this, ← sum_mul, sum_sg_mul (Ne.symm hj'), zero_mul]
  · simp

private theorem vecNorm_sq_eq (v : Vec d) : vecNorm v ^ 2 = ∑ i, v i ^ 2 := by
  simp [vecNorm, EuclideanSpace.norm_sq_eq]

theorem exconv_continuous_frobNorm_rpow {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun B : Mat d ↦ MatrixChaos.frobNorm B ^ p := by
  have : Continuous fun B : Mat d ↦ MatrixChaos.frobNorm B := by
    unfold MatrixChaos.frobNorm MatrixChaos.frob
    fun_prop
  exact this.rpow_const fun _ ↦ Or.inr hp

/-- `|Bᵗe| ≤ |B|_F` for a unit vector `e`. -/
theorem exconv_vecNorm_transpose_le_frobNorm (B : Mat d) {e : Vec d} (he : vecNorm e = 1) :
    vecNorm (matVecMul (matTranspose B) e) ≤ MatrixChaos.frobNorm B := by
  refine le_of_sq_le_sq (?_ : _ ^ 2 ≤ _ ^ 2) (MatrixChaos.frobNorm_nonneg B)
  rw [vecNorm_sq_eq, MatrixChaos.frobNorm_sq_eq_sum_entries, sum_comm]
  have h1 : ∑ a, e a ^ 2 = 1 := by rw [← vecNorm_sq_eq, he, one_pow]
  refine sum_le_sum fun c _ ↦ ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun a ↦ B a c) e
  rw [h1, mul_one] at this
  exact this

/-- The family of signed permutation matrices `R_{k,t}: e_j ↦ sg(t_j) e_{j+k}`. -/
private def sgPerm [NeZero d] (i : Fin d × (Fin d → Bool)) : Mat d :=
  Matrix.of fun a j ↦ if a = j + i.1 then sg (i.2 j) else 0

private theorem isSignedPermutationMatrix_sgPerm [NeZero d] (i : Fin d × (Fin d → Bool)) :
    IsSignedPermutationMatrix (sgPerm i) :=
  ⟨Equiv.addRight i.1, fun j ↦ sg (i.2 j), fun j ↦ by cases h : i.2 j <;> simp [sg, h],
    fun a j ↦ rfl⟩

private theorem sgPerm_mulVec [NeZero d] (i : Fin d × (Fin d → Bool)) (e : Vec d) (a : Fin d) :
    matVecMul (sgPerm i) e a = sg (i.2 (a - i.1)) * e (a - i.1) := by
  change ∑ j, sgPerm i a j * e j = _
  rw [sum_eq_single (a - i.1)]
  · simp [sgPerm]
  · intro j _ hj
    have : a ≠ j + i.1 := fun h ↦ hj (by rw [h]; simp)
    simp [sgPerm, this]
  · simp

private theorem sum_vecNorm_sq [NeZero d] {e' : Vec d} (he : vecNorm e' = 1) (B : Mat d) :
    ∑ i : Fin d × (Fin d → Bool), vecNorm (matVecMul (matTranspose B) (matVecMul (sgPerm i) e')) ^ 2 =
      2 ^ d * MatrixChaos.frobNorm B ^ 2 := by
  have key : ∀ (k : Fin d) (t : Fin d → Bool) (c : Fin d),
      matVecMul (matTranspose B) (matVecMul (sgPerm (k, t)) e') c =
        ∑ j, sg (t j) * (B (j + k) c * e' j) := fun k t c ↦ by
    change ∑ a, B a c * matVecMul (sgPerm (k, t)) e' a = _
    simp_rw [sgPerm_mulVec]
    rw [← Equiv.sum_comp (Equiv.addRight k)]
    exact sum_congr rfl fun j _ ↦ by simp; ring
  have hsum : ∀ c : Fin d, ∑ k : Fin d, ∑ j, B (j + k) c ^ 2 * e' j ^ 2 =
      ∑ a, B a c ^ 2 := fun c ↦ by
    have h1 : ∑ j, e' j ^ 2 = 1 := by rw [← vecNorm_sq_eq, he, one_pow]
    rw [sum_comm]
    calc _ = ∑ j, (∑ a, B a c ^ 2) * e' j ^ 2 := sum_congr rfl fun j _ ↦ by
          rw [← sum_mul]
          exact congrArg (· * e' j ^ 2) (Equiv.sum_comp (Equiv.addLeft j) (fun a ↦ B a c ^ 2))
      _ = _ := by rw [← mul_sum, h1, mul_one]
  rw [MatrixChaos.frobNorm_sq_eq_sum_entries, Fintype.sum_prod_type]
  simp_rw [vecNorm_sq_eq, key]
  calc _ = ∑ k : Fin d, ∑ c : Fin d, ∑ t : Fin d → Bool,
        (∑ j, sg (t j) * (B (j + k) c * e' j)) ^ 2 := sum_congr rfl fun k _ ↦ sum_comm
    _ = ∑ k : Fin d, ∑ c : Fin d, 2 ^ d * ∑ j, (B (j + k) c * e' j) ^ 2 := by
        simp_rw [sum_sq_sg]
    _ = 2 ^ d * ∑ c : Fin d, ∑ k : Fin d, ∑ j, B (j + k) c ^ 2 * e' j ^ 2 := by
        rw [sum_comm, mul_sum]
        simp_rw [← mul_sum, mul_pow]
    _ = _ := by
        simp_rw [hsum]
        rw [sum_comm]

/-- (e.ex.frob), the group Jensen step: a finite family of signed permutation matrices with
`|B|_F^p ≤ d^{p/2} avg_ι |Bᵗ R_ι e'|^p` for every matrix `B`, unit vector `e'` and `p ≥ 2`. -/
theorem exconv_frobNorm_rpow_le [NeZero d] :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (R : ι → Mat d),
      (∀ i, IsSignedPermutationMatrix (R i)) ∧
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (B : Mat d) (p : ℝ), 2 ≤ p →
        MatrixChaos.frobNorm B ^ p ≤ (d : ℝ) ^ (p / 2) * ((Fintype.card ι : ℝ)⁻¹ *
          ∑ i, vecNorm (matVecMul (matTranspose B) (matVecMul (R i) e')) ^ p) := by
  refine ⟨Fin d × (Fin d → Bool), inferInstance, ⟨(0, fun _ ↦ true)⟩, sgPerm,
    isSignedPermutationMatrix_sgPerm, fun e' he B p hp ↦ ?_⟩
  set x : Fin d × (Fin d → Bool) → ℝ :=
    fun i ↦ vecNorm (matVecMul (matTranspose B) (matVecMul (sgPerm i) e')) ^ 2 with hx
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have hN : (Fintype.card (Fin d × (Fin d → Bool)) : ℝ) = d * 2 ^ d := by
    simp [Fintype.card_prod]
  have hmean : (Fintype.card (Fin d × (Fin d → Bool)) : ℝ)⁻¹ * ∑ i, x i =
      MatrixChaos.frobNorm B ^ 2 / d := by
    rw [hx, sum_vecNorm_sq he B, hN]
    field_simp
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (univ : Finset (Fin d × (Fin d → Bool)))
    (fun _ ↦ (Fintype.card (Fin d × (Fin d → Bool)) : ℝ)⁻¹) x (fun _ _ ↦ by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)])
    (fun i _ ↦ by positivity) (by linarith : 1 ≤ p / 2)
  rw [← mul_sum, hmean] at hJ
  have hxp : ∀ i, x i ^ (p / 2) = vecNorm (matVecMul (matTranspose B) (matVecMul (sgPerm i) e')) ^ p :=
    fun i ↦ by
      have : x i = vecNorm (matVecMul (matTranspose B) (matVecMul (sgPerm i) e')) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
      rw [this, ← Real.rpow_mul (vecNorm_nonneg _)]
      congr 1
      ring
  simp_rw [hxp] at hJ
  rw [← mul_sum] at hJ
  have hF := MatrixChaos.frobNorm_nonneg B
  calc MatrixChaos.frobNorm B ^ p = ((d : ℝ) * (MatrixChaos.frobNorm B ^ 2 / d)) ^ (p / 2) := by
        rw [mul_div_cancel₀ _ hd.ne', ← Real.rpow_natCast, ← Real.rpow_mul hF]
        norm_num
        ring_nf
    _ = (d : ℝ) ^ (p / 2) * (MatrixChaos.frobNorm B ^ 2 / d) ^ (p / 2) :=
        Real.mul_rpow hd.le (by positivity)
    _ ≤ _ := by gcongr

end IntermittentField
