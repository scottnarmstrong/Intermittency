module

public import LagrangianIntermittency.Peclet.Gradient.Step

/-!
# The dyadic iteration of Lemma 5.1 (`05-peclet.tex:17-18`)

Iterating `ligrad_step` on the balls `B_{2^{-l} t₀}(x₀)`, where `θ t₀^α ≤ 1`, gives
`E(2^{-l} t₀) ≤ ∏_{j<l} (1 + 2^{d/2-jα}) E(t₀) ≤ exp(2^{d/2+1}/α) E(t₀)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `Σ_{j<l} (1/2)^{jα} ≤ 2/α` for `α ∈ (0, 1]`. -/
theorem ligrad_geom_sum_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (l : ℕ) :
    ∑ j ∈ Finset.range l, ((1 / 2 : ℝ) ^ α) ^ j ≤ 2 / α := by
  set q : ℝ := (1 / 2 : ℝ) ^ α with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q ≤ 1 - α / 2 := by
    have := rpow_one_add_le_one_add_mul_self (s := -1 / 2) (by norm_num) hα.le hα1
    rw [hq]; norm_num at this ⊢; linarith
  have h := mul_neg_geom_sum q l
  have hpos : 0 ≤ ∑ j ∈ Finset.range l, q ^ j := Finset.sum_nonneg fun j _ ↦ pow_nonneg hq0 j
  rw [le_div_iff₀ hα]
  have : (1 - q) * ∑ j ∈ Finset.range l, q ^ j ≤ 1 := by rw [h]; linarith [pow_nonneg hq0 l]
  nlinarith

/-- **Iteration**: `E(2^{-l} t₀) ≤ exp(2^{d/2}·2/α) E(t₀)` when `θ t₀^α ≤ 1`, `b(x₀)` is skew and
`‖b - b(x₀)‖ ≤ θ |x - x₀|^α` on `B_{t₀}(x₀) ⊆ U`. -/
theorem ligrad_iterate [NeZero d] {U : Set (Vec d)} {x₀ : Vec d} {t₀ θ α : ℝ} (ht₀ : 0 < t₀)
    (hα : 0 < α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ) (hθt : θ * t₀ ^ α ≤ 1)
    (hsub : euclideanBall x₀ t₀ ⊆ U) {b : Vec d → Mat d} (hb : Measurable b)
    (hz : matTranspose (b x₀) = -b x₀)
    (hH : ∀ x ∈ euclideanBall x₀ t₀, matrixOperatorNorm (b x - b x₀) ≤ θ * vecNorm (x - x₀) ^ α)
    {v : H1Function U} (hv : IsDivFormWeakSolutionOn (fun x ↦ 1 + b x) U v 0) (l : ℕ) :
    vectorNormalizedL2On (euclideanBall x₀ (t₀ / 2 ^ l)) v.grad ≤
      Real.exp ((1 / 2 : ℝ) ^ (-(d : ℝ) / 2) * (2 / α)) *
        vectorNormalizedL2On (euclideanBall x₀ t₀) v.grad := by
  set c : ℝ := (1 / 2 : ℝ) ^ (-(d : ℝ) / 2) with hc
  set q : ℝ := (1 / 2 : ℝ) ^ α with hq
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hpow : ∀ l : ℕ, (t₀ / 2 ^ l) ^ α = t₀ ^ α * q ^ l := fun l ↦ by
    induction l with
    | zero => simp
    | succ n ih =>
      rw [show t₀ / 2 ^ (n + 1) = t₀ / 2 ^ n * (1 / 2) by ring,
        Real.mul_rpow (by positivity) (by norm_num), ih, pow_succ]
      ring
  have hstep : ∀ n : ℕ, vectorNormalizedL2On (euclideanBall x₀ (t₀ / 2 ^ (n + 1))) v.grad ≤
      Real.exp (c * q ^ n) * vectorNormalizedL2On (euclideanBall x₀ (t₀ / 2 ^ n)) v.grad := by
    intro n
    have hr : 0 < t₀ / 2 ^ n := by positivity
    have hrt : t₀ / 2 ^ n ≤ t₀ := div_le_self ht₀.le (one_le_pow₀ (by norm_num))
    have hball : euclideanBall x₀ (t₀ / 2 ^ n) ⊆ euclideanBall x₀ t₀ := by
      rcases hrt.lt_or_eq with h | h
      · exact euclideanBall_subset_euclideanBall hr.le h
      · rw [h]
    have hδ : θ * (t₀ / 2 ^ n) ^ α ≤ q ^ n := by
      rw [hpow, ← mul_assoc, mul_comm θ, mul_assoc]
      calc t₀ ^ α * (θ * q ^ n) = (θ * t₀ ^ α) * q ^ n := by ring
        _ ≤ 1 * q ^ n := mul_le_mul_of_nonneg_right hθt (pow_nonneg hq0 n)
        _ = q ^ n := one_mul _
    have hst := ligrad_step (U := U) x₀ hr (hball.trans hsub) hb hz
      (δ := θ * (t₀ / 2 ^ n) ^ α) (by positivity) (fun x hx ↦ by
        refine (ligrad_applyMat_norm_le _).trans ((hH x (hball hx)).trans ?_)
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (vecNorm_nonneg _) ?_ hα.le) hθ
        have : vecNorm (x - x₀) ^ 2 < (t₀ / 2 ^ n) ^ 2 := by
          rw [vecNorm_sq_eq_vecNormSq]; exact hx
        exact (pow_lt_pow_iff_left₀ (vecNorm_nonneg _) hr.le two_ne_zero).1 this |>.le) hv
    rw [show t₀ / 2 ^ (n + 1) = t₀ / 2 ^ n / 2 by ring]
    refine hst.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    calc 1 + θ * (t₀ / 2 ^ n) ^ α * c ≤ 1 + c * q ^ n := by nlinarith [mul_le_mul_of_nonneg_left hδ hc0]
      _ ≤ Real.exp (c * q ^ n) := by linarith [Real.add_one_le_exp (c * q ^ n)]
  have hind : ∀ n : ℕ, vectorNormalizedL2On (euclideanBall x₀ (t₀ / 2 ^ n)) v.grad ≤
      Real.exp (c * ∑ j ∈ Finset.range n, q ^ j) *
        vectorNormalizedL2On (euclideanBall x₀ t₀) v.grad := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc _ ≤ Real.exp (c * q ^ n) * vectorNormalizedL2On (euclideanBall x₀ (t₀ / 2 ^ n)) v.grad :=
            hstep n
        _ ≤ Real.exp (c * q ^ n) * (Real.exp (c * ∑ j ∈ Finset.range n, q ^ j) *
              vectorNormalizedL2On (euclideanBall x₀ t₀) v.grad) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = _ := by rw [Finset.sum_range_succ, mul_add, Real.exp_add]; ring
  refine (hind l).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_left (ligrad_geom_sum_le hα hα1 l) hc0

end LagrangianIntermittency
