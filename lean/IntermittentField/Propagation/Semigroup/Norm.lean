module

public import IntermittentField.Propagation.Semigroup.Basic
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # Frobenius bounds for the weighted derivative norm -/

public section

open Homogenization
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ}

/-- The Frobenius length of a tuple is nonnegative. -/
theorem pgsemi_frob_nonneg (V : Fin N → Fin r → Mat d) : 0 ≤ pgsemiFrob V :=
  Real.sqrt_nonneg _

/-- The squared Frobenius length sums the squared matrix lengths. -/
theorem pgsemi_frob_sq (V : Fin N → Fin r → Mat d) :
    pgsemiFrob V ^ 2 = ∑ i, ∑ j, MatrixChaos.frobNorm (V i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The Frobenius length is absolutely homogeneous. -/
theorem pgsemi_frob_smul (c : ℝ) (V : Fin N → Fin r → Mat d) :
    pgsemiFrob (c • V) = |c| * pgsemiFrob V := by
  apply le_antisymm <;> apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
  · exact mul_nonneg (abs_nonneg _) (pgsemi_frob_nonneg V)
  · rw [pgsemi_frob_sq, mul_pow, pgsemi_frob_sq]
    simp only [Pi.smul_apply, MatrixChaos.frobNorm_smul_eq, mul_pow, Finset.mul_sum]
    exact le_rfl
  · exact pgsemi_frob_nonneg _
  · rw [pgsemi_frob_sq, mul_pow, pgsemi_frob_sq]
    simp only [Pi.smul_apply, MatrixChaos.frobNorm_smul_eq, mul_pow, Finset.mul_sum]
    exact le_rfl

/-- A tuple of Frobenius length zero is zero. -/
theorem pgsemi_frob_eq_zero {V : Fin N → Fin r → Mat d} (h : pgsemiFrob V = 0) : V = 0 := by
  have hs := pgsemi_frob_sq V
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  ext i j a b
  have hj : MatrixChaos.frobNorm (V i j) ^ 2 ≤ 0 := hs ▸
    (Finset.single_le_sum (f := fun j ↦ MatrixChaos.frobNorm (V i j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg (fun t _ ↦
        sq_nonneg (MatrixChaos.frobNorm (V k t)))) (Finset.mem_univ i))
  have hz : MatrixChaos.frobNorm (V i j) = 0 := by nlinarith only [hj]
  exact abs_eq_zero.mp (le_antisymm ((MatrixChaos.abs_apply_le_frobNorm _ _ _).trans_eq hz) (abs_nonneg _))

/-- The weighted norm controls each multilinear evaluation on arbitrary directions. -/
theorem pgsemi_weighted_eval_le {f : (Fin N → Fin r → Mat d) → ℝ}
    (hf : pgsemiNorm f ≠ ∞) {l : ℕ} (hl : l ≤ 4) (V : Fin N → Fin r → Mat d)
    (H : Fin l → Fin N → Fin r → Mat d) :
    (1 + pgsemiFrob V) ^ l * |iteratedFDeriv ℝ l f V H| ≤
      (pgsemiNorm f).toReal * ∏ i, pgsemiFrob (H i) := by
  classical
  by_cases h : ∃ i, pgsemiFrob (H i) = 0
  · obtain ⟨i, hi⟩ := h
    rw [(iteratedFDeriv ℝ l f V).map_coord_zero i (pgsemi_frob_eq_zero hi), abs_zero, mul_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ ↦ pgsemi_frob_nonneg _)
  let c (i : Fin l) := pgsemiFrob (H i)
  have hc (i : Fin l) : 0 < c i :=
    lt_of_le_of_ne (pgsemi_frob_nonneg _) (fun he ↦ h ⟨i, he.symm⟩)
  let K (i : Fin l) := (c i)⁻¹ • H i
  have hK (i : Fin l) : pgsemiFrob (K i) ≤ 1 := by
    change pgsemiFrob ((c i)⁻¹ • H i) ≤ 1
    rw [pgsemi_frob_smul, abs_of_nonneg (inv_nonneg.mpr (hc i).le)]
    exact (inv_mul_cancel₀ (hc i).ne').le
  have hunit : ENNReal.ofReal ((1 + pgsemiFrob V) ^ l * |iteratedFDeriv ℝ l f V K|) ≤
      pgsemiNorm f :=
    le_iSup_of_le (⟨l, by omega⟩ : Fin 5) (le_iSup_of_le V (le_iSup_of_le ⟨K, hK⟩ le_rfl))
  have hle : (1 + pgsemiFrob V) ^ l * |iteratedFDeriv ℝ l f V K| ≤ (pgsemiNorm f).toReal := by
    have := ENNReal.toReal_mono hf hunit
    rwa [ENNReal.toReal_ofReal (mul_nonneg
      (pow_nonneg (by linarith only [pgsemi_frob_nonneg V]) _) (abs_nonneg _))] at this
  have hH : (fun i ↦ c i • K i) = H := by
    funext i
    change c i • ((c i)⁻¹ • H i) = H i
    rw [smul_smul, mul_inv_cancel₀ (hc i).ne', one_smul]
  have hprod : 0 ≤ ∏ i, c i := Finset.prod_nonneg fun i _ ↦ (hc i).le
  conv_lhs => rw [← hH, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul,
    abs_of_nonneg hprod, mul_left_comm, mul_comm (∏ i, c i)]
  exact mul_le_mul_of_nonneg_right hle hprod

/-- The zeroth term of the weighted norm bounds the absolute value of the test function. -/
theorem pgsemi_abs_le_norm {f : (Fin N → Fin r → Mat d) → ℝ} (hf : pgsemiNorm f ≠ ∞)
    (V : Fin N → Fin r → Mat d) : |f V| ≤ (pgsemiNorm f).toReal := by
  simpa only [pow_zero, one_mul, Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty,
    mul_one, iteratedFDeriv_zero_apply] using
    pgsemi_weighted_eval_le hf (l := 0) (by omega) V (fun i ↦ Fin.elim0 i)

/-- Multiplying one copy by a coordinate matrix does not increase the Frobenius length. -/
theorem pgsemi_frob_mul_single_le (V : Fin N → Fin r → Mat d) (i : Fin N)
    (a b : Fin d) :
    pgsemiFrob (fun k j ↦ if k = i then V k j * Matrix.single a b 1 else 0) ≤ pgsemiFrob V := by
  classical
  have hbasis : MatrixChaos.frobNorm (Matrix.single a b (1 : ℝ)) = 1 := by
    apply (sq_eq_sq₀ (MatrixChaos.frobNorm_nonneg _) zero_le_one).mp
    rw [MatrixChaos.frobNorm_sq_eq_sum_entries]
    have hs (i j : Fin d) : (Matrix.single a b (1 : ℝ) i j) ^ 2 =
        if i = a then (if j = b then 1 else 0) else 0 := by
      by_cases hi : i = a <;> by_cases hj : j = b <;>
        simp [hi, hj, eq_comm (a := a), eq_comm (a := b)]
    simp_rw [hs]
    simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const_zero, one_pow]
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (pgsemi_frob_nonneg _)
  rw [pgsemi_frob_sq, pgsemi_frob_sq]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split
  · apply pow_le_pow_left₀ (MatrixChaos.frobNorm_nonneg _)
    simpa only [hbasis, mul_one] using MatrixChaos.frobNorm_mul_le (V k j) (Matrix.single a b (1 : ℝ))
  · have hz : MatrixChaos.frobNorm (0 : Mat d) = 0 := by
      simp [MatrixChaos.frobNorm, MatrixChaos.frob_eq_sum_entries]
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

/-- The second derivative on two equal-copy coordinate directions is bounded by `‖f‖*`. -/
theorem pgsemi_second_basis_le {f : (Fin N → Fin r → Mat d) → ℝ}
    (hf : pgsemiNorm f ≠ ∞) (V : Fin N → Fin r → Mat d) (i : Fin N) (a b c e : Fin d) :
    |fderiv ℝ (fderiv ℝ f) V
      (fun k j ↦ if k = i then V k j * Matrix.single a b 1 else 0)
      (fun k j ↦ if k = i then V k j * Matrix.single c e 1 else 0)| ≤ (pgsemiNorm f).toReal := by
  let H : Fin 2 → Fin N → Fin r → Mat d :=
    ![fun k j ↦ if k = i then V k j * Matrix.single a b 1 else 0,
      fun k j ↦ if k = i then V k j * Matrix.single c e 1 else 0]
  have h := pgsemi_weighted_eval_le hf (by omega : 2 ≤ 4) V H
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h
  have hH (k : Fin 2) : pgsemiFrob (H k) ≤ 1 + pgsemiFrob V := by
    fin_cases k
    · exact (pgsemi_frob_mul_single_le V i a b).trans (by linarith)
    · exact (pgsemi_frob_mul_single_le V i c e).trans (by linarith)
  have hpos : 0 < 1 + pgsemiFrob V := by linarith only [pgsemi_frob_nonneg V]
  refine le_of_mul_le_mul_left (h.trans ?_) (pow_pos hpos 2)
  rw [pow_two, mul_comm ((1 + pgsemiFrob V) * (1 + pgsemiFrob V))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hH 0) (hH 1) (pgsemi_frob_nonneg _) hpos.le) ENNReal.toReal_nonneg

/-- The uniform generator bound in Lemma 7.5, with a constant depending only on the dimension. -/
theorem pgsemi_generator_le (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {N r : ℕ}, N ≤ 2 → ∀ {f : (Fin N → Fin r → Mat d) → ℝ}, pgsemiNorm f ≠ ∞ →
      ∀ V, |pgsemiL f V| ≤ C * (pgsemiNorm f).toReal := by
  let S := ∑ a, ∑ b, ∑ c, ∑ e, |MatrixChaos.chat d a b c e|
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨1 + S, by linarith, ?_⟩
  intro N r hN f hf V
  rw [pgsemiL, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ _i : Fin N, S * (pgsemiNorm f).toReal := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      dsimp only [S]
      simp only [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (pgsemi_second_basis_le hf V i a b c e) (abs_nonneg _)
    _ ≤ (1 + S) * (pgsemiNorm f).toReal := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hN' : (N : ℝ) ≤ 2 := by exact_mod_cast hN
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_le_mul_of_nonneg_right hN' hS, hS]) ENNReal.toReal_nonneg

/-- On one copy the covariance generator is the generator of Definition 4.2. -/
theorem pgsemi_generator_one {f : (Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 2 f)
    (V : Fin 1 → Fin r → Mat d) : pgsemiL (fun W ↦ f (W 0)) V = generator f (V 0) := by
  let eval : (Fin 1 → Fin r → Mat d) →L[ℝ] (Fin r → Mat d) := ContinuousLinearMap.proj 0
  have h a b c e :
      fderiv ℝ (fderiv ℝ (fun W ↦ f (W 0))) V
        (fun k j ↦ if k = (0 : Fin 1) then V k j * Matrix.single a b 1 else 0)
        (fun k j ↦ if k = (0 : Fin 1) then V k j * Matrix.single c e 1 else 0) =
      fderiv ℝ (fderiv ℝ f) (V 0)
        (fun j ↦ V 0 j * Matrix.single a b 1) (fun j ↦ V 0 j * Matrix.single c e 1) := by
    let H : Fin 2 → Fin 1 → Fin r → Mat d :=
      ![fun k j ↦ if k = 0 then V k j * Matrix.single a b 1 else 0,
        fun k j ↦ if k = 0 then V k j * Matrix.single c e 1 else 0]
    have hcomp := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin 1 → Fin r → Mat d) ℝ => L H)
      (eval.iteratedFDeriv_comp_right hf V (i := 2) (by norm_num))
    change iteratedFDeriv ℝ 2 (f ∘ eval) V H =
      ((iteratedFDeriv ℝ 2 f (eval V)).compContinuousLinearMap (fun _ ↦ eval)) H at hcomp
    change iteratedFDeriv ℝ 2 (f ∘ eval) V H =
      iteratedFDeriv ℝ 2 f (eval V) (fun k ↦ eval (H k)) at hcomp
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at hcomp
    have h₀ : eval (H 0) = fun j ↦ V 0 j * Matrix.single a b 1 := by
      funext j
      change (if (0 : Fin 1) = 0 then V 0 j * Matrix.single a b 1 else 0) = _
      simp only [ite_true]
    have h₁ : eval (H 1) = fun j ↦ V 0 j * Matrix.single c e 1 := by
      funext j
      change (if (0 : Fin 1) = 0 then V 0 j * Matrix.single c e 1 else 0) = _
      simp only [ite_true]
    change fderiv ℝ (fderiv ℝ (f ∘ eval)) V (H 0) (H 1) =
      fderiv ℝ (fderiv ℝ f) (V 0) _ _
    rwa [h₀, h₁] at hcomp
  rw [pgsemiL, generator, Fin.sum_univ_one]
  simp_rw [h]

end IntermittentField
