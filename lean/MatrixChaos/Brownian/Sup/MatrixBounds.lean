module

public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Positivity

/-! # Polynomial control of operator norms on determinant-one matrices -/

public section

open scoped BigOperators

namespace MatrixChaos.Brownian

private noncomputable def opMap (d : ℕ) :
    (Fin d → Fin d → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap

private theorem opNorm_le_of_entry_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i j, |A i j| ≤ r) :
    matrixOpNorm A ≤ ‖opMap d‖ * r := by
  change ‖opMap d (Matrix.of.symm A)‖ ≤ _
  refine ((opMap d).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (pi_norm_le_iff_of_nonneg hr).2 fun i =>
    (pi_norm_le_iff_of_nonneg hr).2 fun j => by simpa only [Real.norm_eq_abs, Matrix.of_symm_apply] using h i j

private theorem abs_det_le_of_entry_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {r : ℝ} (h : ∀ i j, |A i j| ≤ r) :
    |A.det| ≤ (d.factorial : ℝ) * r ^ d := by
  classical
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => r ^ d) fun σ _ => ?_).trans_eq ?_
  · simp only [Units.smul_def, zsmul_eq_mul, abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs,
      Int.cast_one, one_mul]
    simpa only [Finset.abs_prod, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => abs_nonneg (A (σ i) i))
        fun i _ => h (σ i) i)
  · simp [Fintype.card_perm]

private theorem matrixOpNorm_mul_inv_ge_one {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det = 1) :
    1 ≤ matrixOpNorm A * matrixOpNorm A⁻¹ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hu : IsUnit A.det := hA ▸ isUnit_one
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.mul_nonsing_inv A hu, norm_one, Matrix.cstar_norm_def, matrixOpNorm] using
    (Matrix.l2_opNorm_mul A A⁻¹)

private theorem operator_bounds {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : Matrix (Fin d) (Fin d) ℝ, A.det = 1 →
      matrixOpNorm A ≤ C * (1 + frobNorm A) ^ d ∧
        matrixOpNorm A⁻¹ ≤ C * (1 + frobNorm A) ^ d := by
  cases d with
  | zero => omega
  | succ m =>
    refine ⟨max 1 (‖opMap (m + 1)‖ * (m.factorial : ℝ)), le_max_left _ _, ?_⟩
    intro A hA
    let r := 1 + frobNorm A
    have hr : 1 ≤ r := by dsimp [r]; linarith [frobNorm_nonneg A]
    have hn : 0 ≤ r := zero_le_one.trans hr
    have hC : ‖opMap (m + 1)‖ ≤ max 1 (‖opMap (m + 1)‖ * (m.factorial : ℝ)) := by
      exact (le_mul_of_one_le_right (norm_nonneg (opMap (m + 1)))
        (show (1 : ℝ) ≤ (m.factorial : ℝ) by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero))).trans (le_max_right _ _)
    have hentry (i j) : |A i j| ≤ r :=
      (abs_apply_le_frobNorm A i j).trans (by dsimp [r]; linarith)
    have hInv : A⁻¹ = A.adjugate := by rw [Matrix.inv_def, hA, Ring.inverse_one, one_smul]
    constructor
    · exact (opNorm_le_of_entry_bound A hn hentry).trans
        (mul_le_mul hC (le_self_pow₀ hr (by omega)) hn (zero_le_one.trans (le_max_left _ _)))
    · rw [hInv]
      refine (opNorm_le_of_entry_bound _ (r := (m.factorial : ℝ) * r ^ m) (by positivity) (fun i j => ?_)).trans ?_
      · rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul]
        exact abs_det_le_of_entry_bound _ fun a b => hentry _ _
      · rw [← mul_assoc]
        exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hr (by omega)) (pow_nonneg hn _)
          (zero_le_one.trans (le_max_left _ _))

/-- Control both real powers by a positive Frobenius power with a dimension-dependent constant. -/
theorem opNorm_rpow_add_inv_le_frobNorm (d : ℕ) (hd : 0 < d) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Matrix (Fin d) (Fin d) ℝ, A.det = 1 →
      matrixOpNorm A ^ q + matrixOpNorm A⁻¹ ^ q ≤ C * (1 + frobNorm A) ^ ((d : ℝ) * |q|) := by
  obtain ⟨C, hC, h⟩ := operator_bounds hd
  refine ⟨2 * C ^ |q|, by positivity, ?_⟩
  intro A hA
  obtain ⟨h₁, h₂⟩ := h A hA
  have hab := matrixOpNorm_mul_inv_ge_one hd A hA
  have ha : 0 ≤ matrixOpNorm A := norm_nonneg _
  have hb : 0 ≤ matrixOpNorm A⁻¹ := norm_nonneg _
  have ha' : 0 < matrixOpNorm A := by
    by_contra! hle
    rw [hle.antisymm ha, zero_mul] at hab
    norm_num at hab
  have hb' : 0 < matrixOpNorm A⁻¹ := by
    by_contra! hle
    rw [hle.antisymm hb, mul_zero] at hab
    norm_num at hab
  have hbase : 0 ≤ 1 + frobNorm A := by linarith [frobNorm_nonneg A]
  rw [Real.rpow_natCast_mul hbase, mul_assoc, ← Real.mul_rpow (zero_le_one.trans hC)
    (pow_nonneg hbase _), two_mul]
  have bound {x y : ℝ} (hx : 0 < x) (hxy : 1 ≤ x * y)
      (hX : x ≤ C * (1 + frobNorm A) ^ d) (hY : y ≤ C * (1 + frobNorm A) ^ d) :
      x ^ q ≤ (C * (1 + frobNorm A) ^ d) ^ |q| := by
    by_cases hq : 0 ≤ q
    · rw [abs_of_nonneg hq]
      exact Real.rpow_le_rpow hx.le hX hq
    · rw [abs_of_neg (lt_of_not_ge hq), ← neg_neg q, Real.rpow_neg_eq_inv_rpow, neg_neg]
      exact Real.rpow_le_rpow (inv_nonneg.mpr hx.le)
        (((inv_le_iff_one_le_mul₀ hx).2 (by simpa only [mul_comm] using hxy)).trans hY)
        (neg_nonneg.mpr (le_of_not_ge hq))
  exact add_le_add (bound ha' hab h₁ h₂) (bound hb' (by rwa [mul_comm]) h₂ h₁)

end MatrixChaos.Brownian
