module

public import IntermittentField.Exponents.Projections.ShellBudget
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Geometric weights for the shell band

The scale discount at sections/08-exponents.tex:91–95.
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling AnomalousScaling.TwoLevel
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

private theorem exproj_shell_weight_sum (i : ℤ) {γ : ℝ} (hγ : γ ≤ 1 / 4) :
    HasSum (fun k : {k : ℤ // i < k} ↦ (3 : ℝ) ^ (-(1 - γ) * ((k.1 - i : ℤ) : ℝ)))
      ((3 : ℝ) ^ (-(1 - γ)) / (1 - (3 : ℝ) ^ (-(1 - γ)))) := by
  let e : ℕ ≃ {k : ℤ // i < k} :=
    { toFun := fun n ↦ ⟨i + n + 1, by omega⟩
      invFun := fun k ↦ (k.1 - i - 1).toNat
      left_inv := fun n ↦ by simp; omega
      right_inv := fun k ↦ by ext; simp only; have := k.2; omega }
  let r : ℝ := (3 : ℝ) ^ (-(1 - γ))
  have hr₀ : 0 ≤ r := Real.rpow_nonneg three_pos.le _
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  apply (e.hasSum_iff).mp
  have h := (hasSum_geometric_of_lt_one hr₀ hr).mul_left r
  rw [← div_eq_mul_inv] at h
  refine h.congr_fun fun n ↦ ?_
  change (3 : ℝ) ^ (-(1 - γ) * ((i + (n : ℤ) + 1 - i : ℤ) : ℝ)) = r * r ^ n
  have he : (i + (n : ℤ) + 1 - i : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
  rw [he, Int.cast_natCast, Real.rpow_mul_natCast three_pos.le, pow_succ']

/-- The nonnegative shell discounts in Lemma 8.2(a) have mass at most one. -/
theorem exproj_shell_weights (i : ℤ) {γ : ℝ} (hγ : γ ≤ 1 / 4) :
    Summable (fun k : {k : ℤ // i < k} ↦ (3 : ℝ) ^ (-(1 - γ) * ((k.1 - i : ℤ) : ℝ))) ∧
      (∑' k : {k : ℤ // i < k}, (3 : ℝ) ^ (-(1 - γ) * ((k.1 - i : ℤ) : ℝ))) ≤ 1 := by
  have hsum := exproj_shell_weight_sum i hγ
  refine ⟨hsum.summable, ?_⟩
  let r : ℝ := (3 : ℝ) ^ (-(1 - γ))
  have hbase : (3 : ℝ) ^ (-(3 / 4) : ℝ) ≤ 1 / 2 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) four_ne_zero).1 ?_
    rw [← Real.rpow_mul_natCast three_pos.le, show -(3 / 4 : ℝ) * (4 : ℕ) = (-3 : ℤ) by norm_num,
      Real.rpow_intCast]
    norm_num
  have hr : r ≤ 1 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show -(1 - γ) ≤ -(3 / 4) by linarith)).trans hbase
  rw [hsum.tsum_eq]
  exact (div_le_one (show 0 < 1 - r by linarith only [hr])).2 (by linarith only [hr])

/-- The comparison factor at the base scale times the discounted shell
derivative sum bounds the rescaled essential derivative budget. -/
theorem exproj_skewSize_discount_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (γ : ℝ)
    {i m : ℤ} (him : i ≤ m) {U : Set (Vec d)} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) (hconv : Convex ℝ U) (ω : ℤ → ShellField d) :
    let ζ (k : ℤ) :=
      (3 : ℝ) ^ (-(γ * k)) *
        ((3 : ℝ) ^ k * sSup ((fun x ↦ matrixDerivativeNorm (ShellField.deriv (ω k) x)) '' U) +
         (3 : ℝ) ^ (2 * k) * sSup ((fun x ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) x)) '' U))
    skewSize σ i U (shellBand ω i m) ≤ ENNReal.ofReal
      (σ⁻¹ * (3 : ℝ) ^ (γ * i) *
        ∑ k ∈ Finset.Ioc i m, (3 : ℝ) ^ (-(1 - γ) * ((k - i : ℤ) : ℝ)) * ζ k) := by
  intro ζ
  refine (exproj_skewSize_shellBand_le hσ him hU hUb hconv ω).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hσ.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  let A := sSup ((fun x ↦ matrixDerivativeNorm (ShellField.deriv (ω k) x)) '' U)
  let B := sSup ((fun x ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) x)) '' U)
  have hB : 0 ≤ B := Real.sSup_nonneg fun _ ⟨_, _, he⟩ ↦ he ▸ matrixSecondDerivativeNorm_nonneg _
  have hik := (Finset.mem_Ioc.1 hk).1
  have hdiscount :
      (3 : ℝ) ^ (γ * i) * ((3 : ℝ) ^ (-(1 - γ) * ((k - i : ℤ) : ℝ)) * (3 : ℝ) ^ (-(γ * k))) =
        (3 : ℝ) ^ (i - k) := by
    rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos, ← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  change (3 : ℝ) ^ i * A + (3 : ℝ) ^ (2 * i) * B ≤
    (3 : ℝ) ^ (γ * i) * ((3 : ℝ) ^ (-(1 - γ) * ((k - i : ℤ) : ℝ)) *
      ((3 : ℝ) ^ (-(γ * k)) * ((3 : ℝ) ^ k * A + (3 : ℝ) ^ (2 * k) * B)))
  rw [← mul_assoc] at hdiscount
  rw [← mul_assoc ((3 : ℝ) ^ _), ← mul_assoc, hdiscount, mul_add,
    ← mul_assoc, ← mul_assoc, ← zpow_add₀ three_ne_zero, ← zpow_add₀ three_ne_zero, sub_add_cancel]
  have hscale : (3 : ℝ) ^ (2 * i) ≤ (3 : ℝ) ^ (i - k + 2 * k) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hscale hB)

end IntermittentField
