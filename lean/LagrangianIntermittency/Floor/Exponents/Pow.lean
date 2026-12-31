module

public import LagrangianIntermittency.Frozen.Defs.cellGradientSum
public import LagrangianIntermittency.Floor.Face.Cell
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Two elementary inequalities for the annealed floor (`sections/06-floor.tex:72-82`)

`lifloor_pow_eq`: the `p`-th power of the bound (e.floor.max) in the form `K^p 3^{-(1-δ)p t} e^{λZ}`.
`lifloor_sum_le_of_le`: `I_{m,n}(p) ≤ d^{p-p₀} I_{m,n}(p₀)` for `p ≥ p₀ > 0` and a unit `ξ`, from
`g_{m,n}(ξ) ≤ d` (`liface_cellGradient_le`). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `(K 3^{δZ/2} 3^{-(1-δ)t})^p = K^p 3^{-(1-δ)p t} e^{pδ(log 3)Z/2}`. -/
theorem lifloor_pow_eq {K : ℝ} (hK : 0 ≤ K) (δ t p z : ℝ) :
    (K * (3 : ℝ) ^ (δ * z / 2) * (3 : ℝ) ^ (-(1 - δ) * t)) ^ p =
      K ^ p * (3 : ℝ) ^ (-((1 - δ) * p) * t) * Real.exp (p * δ * Real.log 3 / 2 * z) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_def_of_pos h3, Real.rpow_def_of_pos h3, Real.rpow_def_of_pos h3, ← Real.exp_mul,
    ← Real.exp_mul]
  simp only [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Monotonicity in the order, from the bound `3^{-(m-n)}|𝔹_Q ξ| ≤ d`. -/
theorem lifloor_sum_le_of_le (M : ABKModel d) {p p₀ : ℝ} (hp₀ : 0 < p₀) (hp : p₀ ≤ p) {m n : ℤ}
    (hnm : n + 2 ≤ m) {ξ : Vec d} (hξ : vecNorm ξ = 1) (ω : ℤ → ShellField d) :
    cellGradientSum M p m n ξ ω ≤ (d : ℝ) ^ (p - p₀) * cellGradientSum M p₀ m n ξ ω := by
  have := neZero_of_model M
  set T : (cellIndex d n (m - 2)) → ℝ := fun y ↦ (3 : ℝ) ^ (-(m - n)) * vecNorm
    (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) with hT
  have hT0 : ∀ y, 0 ≤ T y := fun _ ↦ mul_nonneg (by positivity) (vecNorm_nonneg _)
  have hTd : ∀ y, T y ≤ d := fun y ↦ by
    have := liface_cellGradient_le M hnm y.2 ω ξ
    rwa [hξ, mul_one] at this
  unfold cellGradientSum cellAvg
  by_cases hN : Nat.card (cellIndex d n (m - 2)) = 0
  · simp [hN]
  · have := Nat.finite_of_card_ne_zero hN
    have := Fintype.ofFinite (cellIndex d n (m - 2))
    have hpos : (0 : ℝ) < Nat.card (cellIndex d n (m - 2)) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hpos, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have h1 : T y ^ p = T y ^ p₀ * T y ^ (p - p₀) := by
      rw [← Real.rpow_add' (hT0 y) (by linarith)]; congr 1; ring
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hT0 y) (hTd y) (by linarith))
      (Real.rpow_nonneg (hT0 y) _) |>.trans_eq (by ring)

end LagrangianIntermittency
