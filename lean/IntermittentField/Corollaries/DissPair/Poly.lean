module

public import AnomalousScaling.Frozen.Defs.cube
import Mathlib.Analysis.Matrix.Normed

/-! # Continuity and polynomial growth of the quadratic forms `B ↦ |B e|²`, `Y ↦ e·Y e` -/

public section

open Homogenization
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

theorem dpair_continuous_vecNormSq (e : Vec d) :
    Continuous fun B : Mat d ↦ vecNormSq (matVecMul B e) := by
  unfold vecNormSq vecDot matVecMul
  fun_prop

theorem dpair_continuous_vecDot (e : Vec d) :
    Continuous fun B : Mat d ↦ vecDot e (matVecMul B e) := by
  unfold vecDot matVecMul
  fun_prop

theorem dpair_abs_matVecMul_le (B : Mat d) (e : Vec d) (i : Fin d) :
    |matVecMul B e i| ≤ d * ‖B‖ * ‖e‖ := by
  unfold matVecMul
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |B i j * e j| ≤ ∑ _j : Fin d, ‖B‖ * ‖e‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_le_pi_norm e j)
          (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem dpair_vecNormSq_le (B : Mat d) (e : Vec d) :
    vecNormSq (matVecMul B e) ≤ d ^ 3 * ‖e‖ ^ 2 * ‖B‖ ^ 2 := by
  unfold vecNormSq vecDot
  calc ∑ i, matVecMul B e i * matVecMul B e i ≤ ∑ _i : Fin d, (d * ‖B‖ * ‖e‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (dpair_abs_matVecMul_le B e i) 2
    _ = _ := by simp; ring

theorem dpair_abs_vecDot_le (B : Mat d) (e : Vec d) :
    |vecDot e (matVecMul B e)| ≤ d ^ 2 * ‖e‖ ^ 2 * ‖B‖ := by
  unfold vecDot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |e i * matVecMul B e i| ≤ ∑ _i : Fin d, ‖e‖ * (d * ‖B‖ * ‖e‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm e i) (dpair_abs_matVecMul_le B e i) (abs_nonneg _)
          (norm_nonneg _)
    _ = _ := by simp; ring

theorem dpair_poly_of_le {E : Type*} [NormedAddCommGroup E] {g : E → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h : ∀ x, |g x| ≤ A * ‖x‖ ^ 2 + B * ‖x‖ ^ 4) :
    ∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q) := by
  refine ⟨A + B, 4, fun x ↦ ?_⟩
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have ht : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 4 := by nlinarith [sq_nonneg (‖x‖ ^ 2 - 1), sq_nonneg ‖x‖]
  have h4 : 0 ≤ ‖x‖ ^ 4 := by positivity
  nlinarith [h x]

theorem dpair_abs_vecNormSq_le (B : Mat d) (e : Vec d) :
    |vecNormSq (matVecMul B e)| ≤ d ^ 3 * ‖e‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [abs_of_nonneg (by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)]
  exact dpair_vecNormSq_le B e

end IntermittentField
