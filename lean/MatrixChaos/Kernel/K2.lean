module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.IsPosDefKernel
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral

/-! # Elementary properties of the kernels `κ₀ φ * φ̃` of condition (K2)

Under (K2) (`01-statements.tex:327`) the kernel is `k₀(a - b) = κ₀ ∫ φ(y - a) φ(y - b) dy`, hence
positive definite; it is nonnegative, vanishes outside the unit ball and is globally Lipschitz. -/

public section

open MeasureTheory

namespace MatrixChaos.Kernel

variable {d : ℕ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {κ₀ : ℝ}

/-- The covariance form of a (K2) kernel. -/
theorem k2_apply_sub (h : SatisfiesK2 k₀ κ₀ φ) (a b : EuclideanSpace ℝ (Fin d)) :
    k₀ (a - b) = κ₀ * ∫ y, φ (y - a) * φ (y - b) := by
  obtain ⟨-, -, -, -, -, -, hk⟩ := h
  rw [hk, ← integral_sub_right_eq_self (fun y => φ y * φ (y - (a - b))) b]
  refine congrArg _ (integral_congr_ae (.of_forall fun y => ?_))
  dsimp only
  rw [mul_comm, show y - b - (a - b) = y - a by abel]

theorem k2_apply_zero (h : SatisfiesK2 k₀ κ₀ φ) : k₀ 0 = κ₀ := by
  obtain ⟨-, -, -, -, -, hL2, hk⟩ := h
  simp [hk, ← sq, hL2]

theorem k2_nonneg (h : SatisfiesK2 k₀ κ₀ φ) (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ k₀ z := by
  obtain ⟨hκ, -, -, hpos, -, -, hk⟩ := h
  rw [hk]
  exact mul_nonneg hκ.le (integral_nonneg fun y => mul_nonneg (hpos _) (hpos _))

theorem k2_eq_zero (h : SatisfiesK2 k₀ κ₀ φ) {z : EuclideanSpace ℝ (Fin d)} (hz : 1 ≤ ‖z‖) :
    k₀ z = 0 := by
  obtain ⟨-, -, -, -, hsupp, -, hk⟩ := h
  have hsmall : ∀ w, φ w ≠ 0 → ‖w‖ < 1 / 2 := fun w hw =>
    mem_ball_zero_iff.1 (hsupp (subset_tsupport φ hw))
  have h0 : ∀ y, φ y * φ (y - z) = 0 := by
    intro y
    by_contra hne
    have h1 := hsmall y (left_ne_zero_of_mul hne)
    have h2 := hsmall (y - z) (right_ne_zero_of_mul hne)
    have h3 := norm_sub_le y (y - z)
    rw [sub_sub_cancel] at h3
    linarith
  simp [hk, h0]

/-- A (K2) kernel is globally Lipschitz. -/
theorem k2_exists_abs_sub_le (h : SatisfiesK2 k₀ κ₀ φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z w, |k₀ z - k₀ w| ≤ L * ‖z - w‖ := by
  obtain ⟨hκ, hφ, hc, hpos, -, -, hk⟩ := h
  obtain ⟨C, hC⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  have hint : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have hprod : ∀ z, Integrable fun y => φ y * φ (y - z) := fun z =>
    (hφ.continuous.mul (hφ.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      hc.mul_right
  have hI : 0 ≤ ∫ y, φ y := integral_nonneg hpos
  refine ⟨κ₀ * (C * ∫ y, φ y), by have := hκ.le; positivity, fun z w => ?_⟩
  have hle : ‖∫ y, (φ y * φ (y - z) - φ y * φ (y - w))‖ ≤ ∫ y, C * ‖z - w‖ * φ y := by
    refine norm_integral_le_of_norm_le (hint.const_mul _) (.of_forall fun y => ?_)
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hpos y), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hpos y)
    have := hC.norm_sub_le (y - z) (y - w)
    rwa [sub_sub_sub_cancel_left, norm_sub_rev w] at this
  rw [integral_sub (hprod z) (hprod w), integral_const_mul, Real.norm_eq_abs] at hle
  rw [hk, hk, ← mul_sub, abs_mul, abs_of_pos hκ]
  exact (mul_le_mul_of_nonneg_left hle hκ.le).trans_eq (by ring)

/-- A (K2) kernel is positive definite. -/
theorem k2_isPosDefKernel (h : SatisfiesK2 k₀ κ₀ φ) : IsPosDefKernel k₀ := by
  intro n x
  have hk := k2_apply_sub h
  obtain ⟨hκ, hφ, hc, -⟩ := h
  have hint : ∀ a b, Integrable fun y => φ (y - a) * φ (y - b) := fun a b =>
    ((hφ.continuous.comp (by fun_prop)).mul
      (hφ.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f' := fun y => φ (y - b))
        (hc.comp_homeomorph (Homeomorph.subRight a)))
  refine .of_dotProduct_mulVec_nonneg (.ext fun i j => ?_) fun c => ?_
  · simp only [Matrix.of_apply, star_trivial, hk, mul_comm]
  have hform : star c ⬝ᵥ (Matrix.of (fun i j => k₀ (x i - x j))).mulVec c
      = κ₀ * ∫ y, (∑ i, c i * φ (y - x i)) ^ 2 := by
    have hsq : ∀ y, (∑ i, c i * φ (y - x i)) ^ 2
        = ∑ i, ∑ j, c i * c j * (φ (y - x i) * φ (y - x j)) := fun y => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [hsq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint (x i) (x j)).const_mul _]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hint (x i) (x j)).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hk]
    ring
  rw [hform]
  exact mul_nonneg hκ.le (integral_nonneg fun y => sq_nonneg _)

end MatrixChaos.Kernel
