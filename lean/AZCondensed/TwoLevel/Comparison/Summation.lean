module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Ring.GeomSum

/-! # Summing the decay and uniform terms in the residual budget -/

public section

open scoped BigOperators

namespace AZCondensed.TwoLevel

private theorem geometric_Ioc_le (J : ℕ) (hJ : 0 < J) (c b : ℤ) :
    let r : ℝ := (3 : ℝ) ^ (-(1 / (J : ℝ)))
    (∑ i ∈ Finset.Ioc c b, (3 : ℝ) ^ (-((i - c : ℤ) : ℝ) / J)) ≤ (1 - r)⁻¹ := by
  intro r
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (one_div_pos.mpr hJ'))
  rw [Int.Ioc_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  have he (n : ℕ) : (3 : ℝ) ^ (-(((c + 1 + (n : ℤ) - c : ℤ) : ℝ)) / J) = r ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    push_cast
    ring
  calc
    _ ≤ ∑ n ∈ Finset.range (b - c).toNat, r ^ n := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [he, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr₀ _) hr₁.le
    _ ≤ _ := by
      rw [← one_div, le_div_iff₀ (sub_pos.mpr hr₁), geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg hr₀ _)

/-- The sum of the residual budgets has the same order as the directional
slope error, for a chain of length at most (3Jh). -/
theorem twoLevel_residual_budget_sum (J : ℕ) (hJ : 0 < J) :
    ∃ B > (0 : ℝ), ∀ (c b : ℤ) (h p q γ : ℝ),
      0 ≤ h → 0 ≤ p → 0 ≤ γ → ((b - c : ℤ) : ℝ) ≤ 3 * (J : ℝ) * h →
      h * Real.sqrt γ ≤ 1 →
      (∑ i ∈ Finset.Ioc c b, (p * γ * ((3 : ℝ) ^ (-((i - c : ℤ) : ℝ) / J) + Real.sqrt γ) +
        h ^ 3 * γ * Real.sqrt (p * q))) ≤ B * γ * (p + h ^ 4 * Real.sqrt (p * q)) := by
  let r : ℝ := (3 : ℝ) ^ (-(1 / (J : ℝ)))
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (one_div_pos.mpr hJ'))
  have hB : 0 < (1 - r)⁻¹ := inv_pos.mpr (sub_pos.mpr hr)
  refine ⟨(1 - r)⁻¹ + 3 * (J : ℝ), by positivity, ?_⟩
  intro c b h p q γ hh hp hγ hgap hsmall
  let I := Finset.Ioc c b
  have hlen : (I.card : ℝ) ≤ 3 * (J : ℝ) * h := by
    rw [Int.card_Ioc]
    by_cases hcb : c ≤ b
    · rwa [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    · rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]
      positivity
  have hgeo := geometric_Ioc_le J hJ c b
  have hlen' : (I.card : ℝ) * Real.sqrt γ ≤ 3 * (J : ℝ) := by
    calc
      _ ≤ (3 * (J : ℝ) * h) * Real.sqrt γ :=
        mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg _)
      _ = 3 * (J : ℝ) * (h * Real.sqrt γ) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left hgeo (mul_nonneg hp hγ)
  have h₂ := mul_le_mul_of_nonneg_left hlen' (mul_nonneg hp hγ)
  have h₃ := mul_le_mul_of_nonneg_right hlen
    (show 0 ≤ h ^ 3 * γ * Real.sqrt (p * q) by positivity)
  have h₄ : 0 ≤ (1 - r)⁻¹ * (h ^ 4 * γ * Real.sqrt (p * q)) := by positivity
  convert add_le_add (add_le_add h₁ h₂) (le_trans h₃ (le_add_of_nonneg_left h₄)) using 1 <;> ring

end AZCondensed.TwoLevel
