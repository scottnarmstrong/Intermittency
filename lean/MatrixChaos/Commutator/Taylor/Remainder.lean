module

public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NoncommRing

/-! # The quadratic commutator term in a product of exponentials

Three derivative bounds on an interval give the cubic remainder in the Frobenius norm. -/

public section

open NormedSpace
open scoped Nat

namespace MatrixChaos.Commutator

private theorem norm_exp_le_mul (A : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x : A) :
    ‖exp x‖ ≤ max 1 ‖(1 : A)‖ * Real.exp ‖x‖ := by
  let k := max 1 ‖(1 : A)‖
  have hp (n : ℕ) : ‖x ^ n‖ ≤ k * ‖x‖ ^ n := by
    cases n with
    | zero => simpa only [pow_zero, mul_one] using (le_max_right 1 ‖(1 : A)‖)
    | succ n =>
      exact (norm_pow_le' x n.succ_pos).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  rw [Real.exp_eq_exp_ℝ, exp_eq_tsum_div, exp_eq_tsum ℝ, ← tsum_mul_left]
  change ‖∑' n : ℕ, (↑n ! : ℝ)⁻¹ • x ^ n‖ ≤ ∑' n : ℕ, k * (‖x‖ ^ n / n !)
  refine (norm_tsum_le_tsum_norm (norm_expSeries_summable' (𝕂 := ℝ) x)).trans ?_
  refine Summable.tsum_le_tsum ?_ (norm_expSeries_summable' (𝕂 := ℝ) x)
    ((Real.summable_pow_div_factorial _).mul_left k)
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (↑n ! : ℝ)⁻¹ * (k * ‖x‖ ^ n) := mul_le_mul_of_nonneg_left (hp n) (by positivity)
    _ = _ := by ring

private theorem bound_from_derivative {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : ℝ → A} (h : ∀ t, HasDerivAt f (g t) t) (h0 : f 0 = 0)
    {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hg : ∀ t ∈ Set.Icc (-r) r, ‖g t‖ ≤ C) :
    ∀ t ∈ Set.Icc (-r) r, ‖f t‖ ≤ C * r := by
  intro t ht
  have hz : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨neg_nonpos.mpr hr, hr⟩
  have hm := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (h s).hasDerivWithinAt) hg hz ht
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hC)

private theorem norm_exp_mul_exp_sub_commutator_le {A : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (a b : A)
    (β : ℝ) (hβ : |β| ≤ 1) :
    ‖exp (β • a) * exp (β • b) - exp (β • (a + b)) -
      (β ^ 2 / 2) • (a * b - b * a)‖ ≤
      let k := max 1 ‖(1 : A)‖
      (k ^ 2 + k) * |β| ^ 3 * ((‖a‖ + ‖b‖) ^ 3 * Real.exp (‖a‖ + ‖b‖)) := by
  let k := max 1 ‖(1 : A)‖
  let v := ‖a‖ + ‖b‖
  let r := |β|
  let T (x : A) := a * x + x * b
  let S (x : A) := (a + b) * x
  let F (t : ℝ) := exp (t • a) * exp (t • b)
  let G (t : ℝ) := exp (t • (a + b))
  let D := a * b - b * a
  have hk : 0 ≤ k := zero_le_one.trans (le_max_left _ _)
  have hv : 0 ≤ v := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hT (x : A) : ‖T x‖ ≤ v * ‖x‖ := by
    calc
      _ ≤ ‖a‖ * ‖x‖ + ‖x‖ * ‖b‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = _ := by dsimp [v]; ring
  have hS (x : A) : ‖S x‖ ≤ v * ‖x‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
  have dT {f : ℝ → A} {x : A} {t : ℝ} (h : HasDerivAt f x t) :
      HasDerivAt (fun s => T (f s)) (T x) t :=
    (h.const_mul a).add (h.mul_const b)
  have dS {f : ℝ → A} {x : A} {t : ℝ} (h : HasDerivAt f x t) :
      HasDerivAt (fun s => S (f s)) (S x) t := h.const_mul (a + b)
  have dF (t : ℝ) : HasDerivAt F (T (F t)) t := by
    simpa only [F, T, mul_assoc, Pi.mul_def] using
      (hasDerivAt_exp_smul_const' a t).mul (hasDerivAt_exp_smul_const b t)
  have dG (t : ℝ) : HasDerivAt G (S (G t)) t := hasDerivAt_exp_smul_const' (a + b) t
  have hF0 : F 0 = 1 := by simp [F, exp_zero]
  have hG0 : G 0 = 1 := by simp [G, exp_zero]
  have hExp (x : A) {t : ℝ} (ht : t ∈ Set.Icc (-r) r) :
      ‖exp (t • x)‖ ≤ k * Real.exp ‖x‖ := by
    refine (norm_exp_le_mul A _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hk)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ((abs_le.mpr ht).trans hβ)
  have hF {t : ℝ} (ht : t ∈ Set.Icc (-r) r) : ‖F t‖ ≤ k ^ 2 * Real.exp v := by
    calc
      _ ≤ (k * Real.exp ‖a‖) * (k * Real.exp ‖b‖) :=
        (norm_mul_le _ _).trans (mul_le_mul (hExp a ht) (hExp b ht) (norm_nonneg _) (by positivity))
      _ = _ := by dsimp [v]; rw [Real.exp_add]; ring
  have hG {t : ℝ} (ht : t ∈ Set.Icc (-r) r) : ‖G t‖ ≤ k * Real.exp v :=
    (hExp (a + b) ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (norm_add_le a b)) hk)
  let C := (k ^ 2 + k) * (v ^ 3 * Real.exp v)
  have hC : 0 ≤ C := mul_nonneg (add_nonneg (sq_nonneg _) hk) (by positivity)
  have h3 (t : ℝ) (ht : t ∈ Set.Icc (-r) r) :
      ‖T (T (T (F t))) - S (S (S (G t)))‖ ≤ C := by
    have chain {U : A → A} (hU : ∀ x, ‖U x‖ ≤ v * ‖x‖) {x : A} {M : ℝ}
        (hx : ‖x‖ ≤ M) : ‖U (U (U x))‖ ≤ v * (v * (v * M)) :=
      (hU _).trans (mul_le_mul_of_nonneg_left
        ((hU _).trans (mul_le_mul_of_nonneg_left
          ((hU _).trans (mul_le_mul_of_nonneg_left hx hv)) hv)) hv)
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add (chain hT (hF ht)) (chain hS (hG ht))
      _ = C := by dsimp [C]; ring
  have h2 := bound_from_derivative (f := fun t => T (T (F t)) - S (S (G t)) - D)
    (fun t => ((dT (dT (dF t))).sub (dS (dS (dG t)))).sub_const D)
    (by rw [hF0, hG0]; dsimp [T, S, D]; noncomm_ring)
    (abs_nonneg β) hC h3
  have h1 := bound_from_derivative (f := fun t => T (F t) - S (G t) - t • D)
    (fun t => by simpa only [one_smul, id_eq, Pi.sub_def] using
      ((dT (dF t)).sub (dS (dG t))).sub ((hasDerivAt_id t).smul_const D))
    (by rw [hF0, hG0]; simp [T, S])
    (abs_nonneg β) (mul_nonneg hC (abs_nonneg β)) h2
  have dquad (t : ℝ) : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) • D) (t • D) t := by
    convert ((hasDerivAt_pow 2 t).div_const 2).smul_const D using 2
    norm_num
  have h0 := bound_from_derivative (f := fun t => F t - G t - (t ^ 2 / 2) • D)
    (fun t => ((dF t).sub (dG t)).sub (dquad t))
    (by rw [hF0, hG0]; simp)
    (abs_nonneg β) (mul_nonneg (mul_nonneg hC (abs_nonneg β)) (abs_nonneg β)) h1 β
    ⟨neg_abs_le β, le_abs_self β⟩
  exact h0.trans_eq (by dsimp [C, r]; ring)

/-- Frobenius estimate for the exponential commutator after subtraction of its quadratic term. -/
theorem frobNorm_exp_mul_exp_sub_commutator_le {d : ℕ} (a b : Matrix (Fin d) (Fin d) ℝ)
    (β : ℝ) (hβ : |β| ≤ 1) :
    frobNorm (exp (β • a) * exp (β • b) - exp (β • (a + b)) -
      (β ^ 2 / 2) • (a * b - b * a)) ≤
      let k := max 1 (frobNorm (1 : Matrix (Fin d) (Fin d) ℝ))
      (k ^ 2 + k) * |β| ^ 3 *
        ((frobNorm a + frobNorm b) ^ 3 * Real.exp (frobNorm a + frobNorm b)) := by
  open scoped Matrix.Norms.Frobenius in
  have hnorm (M : Matrix (Fin d) (Fin d) ℝ) : ‖M‖ = frobNorm M := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, frobNorm, frob, Matrix.trace]
    congr 1
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
  open scoped Matrix.Norms.Frobenius in
  have h := norm_exp_mul_exp_sub_commutator_le a b β hβ
  simp only [hnorm] at h
  exact h

end MatrixChaos.Commutator
