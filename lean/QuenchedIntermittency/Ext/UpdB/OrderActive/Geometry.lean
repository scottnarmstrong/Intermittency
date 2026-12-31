module

public import AnomalousScaling.Model.Core.Rotation
import AnomalousScaling.Fresh.Vector.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Deterministic estimates for the active matrix

A quadratic-form net controls the first-order term of the identity perturbation.
The net error vanishes with the operator norm of the perturbation.
-/

public section

open Homogenization Book.Ch02 Matrix

namespace QuenchedIntermittency.OrderActive

variable {d : ℕ}

/-- An identity perturbation of trace zero has operator norm at least one. -/
theorem one_le_activeMatrix_norm [NeZero d] (T : Mat d) (hT : trace T = 0) :
    1 ≤ matrixOperatorNorm (1 + T) := by
  classical
  have htrace : trace (1 + T) = (d : ℝ) := by
    rw [trace_add, hT, add_zero, trace_one, Fintype.card_fin]
  have h := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin d) _ ↦
    (le_abs_self ((1 + T) i i)).trans (abs_entry_le_matrixOperatorNorm (1 + T) i i)
  change trace (1 + T) ≤ _ at h
  simp only [htrace, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using h)
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)) : 0 < (d : ℝ))

private theorem quadratic_le_near (T : Mat d) {u v : Vec d} {δ : ℝ}
    (hu : vecNorm u = 1) (hv : vecNorm v = 1) (hclose : vecNorm (u - v) ≤ δ) :
    vecDot u (matVecMul T u) ≤ vecDot v (matVecMul T v) + 2 * δ * matrixOperatorNorm T := by
  change u ⬝ᵥ (T *ᵥ u) ≤ v ⬝ᵥ (T *ᵥ v) + _
  have split : u ⬝ᵥ (T *ᵥ u) =
      v ⬝ᵥ (T *ᵥ v) + (u - v) ⬝ᵥ (T *ᵥ u) + v ⬝ᵥ (T *ᵥ (u - v)) := by
    rw [sub_dotProduct, mulVec_sub, dotProduct_sub]
    ring
  have h₁ := (le_abs_self (vecDot (u - v) (matVecMul T u))).trans
    (abs_vecDot_le_vecNorm_mul_vecNorm (u - v) (matVecMul T u))
  have h₂ := (le_abs_self (vecDot v (matVecMul T (u - v)))).trans
    (abs_vecDot_le_vecNorm_mul_vecNorm v (matVecMul T (u - v)))
  have h₃ := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm T u
  have h₄ := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm T (u - v)
  rw [hu, mul_one] at h₃
  rw [hv, one_mul] at h₂
  have h₁' := h₁.trans (mul_le_mul hclose h₃ (vecNorm_nonneg _) (by
    exact (vecNorm_nonneg _).trans hclose))
  have h₂' := h₂.trans (h₄.trans (mul_le_mul_of_nonneg_left hclose (matrixOperatorNorm_nonneg _)))
  change (u - v) ⬝ᵥ (T *ᵥ u) ≤ _ at h₁'
  change v ⬝ᵥ (T *ᵥ (u - v)) ≤ _ at h₂'
  rw [split]
  linarith only [h₁', h₂']

private theorem perturbation_norm_sq_le (T : Mat d) {u : Vec d} (hu : vecNorm u = 1) :
    vecNorm (matVecMul (1 + T) u) ^ 2 ≤
      1 + 2 * vecDot u (matVecMul T u) + matrixOperatorNorm T ^ 2 := by
  have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm T u
  rw [hu, mul_one] at h
  have hs := pow_le_pow_left₀ (vecNorm_nonneg _) h 2
  have hu' : u ⬝ᵥ u = 1 := by
    change vecNormSq u = _
    rw [← vecNorm_sq_eq_vecNormSq, hu, one_pow]
  rw [vecNorm_sq_eq_vecNormSq] at hs ⊢
  change ((1 + T) *ᵥ u) ⬝ᵥ ((1 + T) *ᵥ u) ≤
    1 + 2 * (u ⬝ᵥ (T *ᵥ u)) + matrixOperatorNorm T ^ 2
  simp only [add_mulVec, one_mulVec]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hu', dotProduct_comm (T *ᵥ u) u]
  change (T *ᵥ u) ⬝ᵥ (T *ᵥ u) ≤ _ at hs
  linarith only [hs]

/-- At each positive order the norm of the identity perturbation is bounded
by the sum of the exponentials on a finite net, times an error exponential. -/
theorem activeMatrix_rpow_le_net (T : Mat d) (N : Finset (Vec d)) {δ p : ℝ} (hp : 0 < p)
    (hnet : ∀ u : Vec d, vecNorm u = 1 → ∃ v ∈ N, vecNorm v = 1 ∧ vecNorm (u - v) ≤ δ) :
    matrixOperatorNorm (1 + T) ^ p ≤
      ∑ v ∈ N, Real.exp (p * vecDot v (matVecMul T v)) *
        Real.exp (p * (2 * δ * matrixOperatorNorm T + matrixOperatorNorm T ^ 2 / 2)) := by
  classical
  have hp₀ := hp.ne'
  let B := ∑ v ∈ N, Real.exp (p * vecDot v (matVecMul T v)) *
    Real.exp (p * (2 * δ * matrixOperatorNorm T + matrixOperatorNorm T ^ 2 / 2))
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
  suffices h : matrixOperatorNorm (1 + T) ≤ B ^ (1 / p) by
    have hb := Real.rpow_le_rpow (matrixOperatorNorm_nonneg _) h hp.le
    rwa [← Real.rpow_mul hB, one_div_mul_cancel hp₀, Real.rpow_one] at hb
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity : 0 ≤ B ^ (1 / p))
  intro u hu
  let v := WithLp.ofLp u
  have hv : vecNorm v = 1 := hu
  obtain ⟨w, hw, hwUnit, hdist⟩ := hnet v hv
  have hnear := quadratic_le_near T hv hwUnit hdist
  let a := vecDot w (matVecMul T w) + 2 * δ * matrixOperatorNorm T + matrixOperatorNorm T ^ 2 / 2
  have hsq := perturbation_norm_sq_le T hv
  have hm : vecNorm (matVecMul (1 + T) v) ≤ Real.exp a := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [← Real.exp_nat_mul]
    push_cast
    have h := Real.add_one_le_exp (2 * a)
    dsimp only [a] at h ⊢
    linarith only [hsq, hnear, h]
  have he : Real.exp a ^ p ≤ B := by
    rw [← Real.exp_mul]
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun j _ ↦
      show 0 ≤ Real.exp (p * vecDot j (matVecMul T j)) *
        Real.exp (p * (2 * δ * matrixOperatorNorm T + matrixOperatorNorm T ^ 2 / 2)) by positivity) hw)
    rw [← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have hbound := Real.rpow_le_rpow (Real.rpow_nonneg (Real.exp_pos a).le p) he (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul (Real.exp_pos _).le, mul_div_cancel₀ _ hp₀, Real.rpow_one] at hbound
  have eu : u = WithLp.toLp 2 v := rfl
  rw [eu, Matrix.toEuclideanCLM_toLp]
  exact hm.trans hbound

end QuenchedIntermittency.OrderActive
