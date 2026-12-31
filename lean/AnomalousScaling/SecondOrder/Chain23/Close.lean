module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

/-!
# The constant in the chain induction

The numerical closure in AZ `sections/11-second-order.tex:249-259`.
-/

public section

open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- The two smallness inequalities used to sum the binomial families (for every `p ≥ 1`). -/
theorem so_chain_summation_smallness_of_one_le {p C' γ : ℝ} (hp : 1 ≤ p) (hC : 1 ≤ C')
    (hsmall : 4 * Real.exp 1 * (24 * C' ^ (4 : ℕ)) * p * Real.sqrt γ ≤ 1) :
    24 * C' ^ (4 : ℕ) * Real.sqrt (2 * p * γ) ≤ 1 ∧ 128 * C' * Real.sqrt (p * γ) ≤ 1 := by
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hC₀ := zero_le_one.trans hC
  have he : 2 ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  have he₁ : 2 ≤ 4 * Real.exp 1 := by linarith only [he]
  have hC₄ : C' ≤ C' ^ (4 : ℕ) := by
    rw [show (4 : ℕ) = 1 + 3 by decide, pow_add, pow_one]
    exact le_mul_of_one_le_right hC₀ (one_le_pow₀ hC)
  have h₁ : Real.sqrt (2 * p) ≤ 2 * p := (Real.sqrt_le_iff).2 ⟨by positivity, by
    nlinarith only [mul_nonneg hp₀ (show 0 ≤ p - 1 by linarith only [hp])]⟩
  have h₂ : Real.sqrt p ≤ p := (Real.sqrt_le_iff).2 ⟨hp₀, by
    nlinarith only [mul_nonneg hp₀ (show 0 ≤ p - 1 by linarith only [hp])]⟩
  constructor
  · rw [Real.sqrt_mul (mul_nonneg two_pos.le hp₀), ← mul_assoc]
    calc
      _ ≤ 24 * C' ^ (4 : ℕ) * (2 * p) * Real.sqrt γ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) (Real.sqrt_nonneg _)
      _ ≤ 4 * Real.exp 1 * (24 * C' ^ (4 : ℕ)) * p * Real.sqrt γ := by
        have h0 : 0 ≤ 24 * C' ^ (4 : ℕ) * p * Real.sqrt γ := by positivity
        nlinarith only [mul_le_mul_of_nonneg_right he₁ h0]
      _ ≤ 1 := hsmall
  · rw [Real.sqrt_mul hp₀, ← mul_assoc]
    have hcoef : 128 * C' ≤ 4 * Real.exp 1 * (24 * C' ^ (4 : ℕ)) := by
      calc
        _ ≤ 192 * C' := by gcongr; norm_num
        _ ≤ (4 * Real.exp 1 * 24) * C' ^ (4 : ℕ) :=
          mul_le_mul (by linarith only [he]) hC₄ hC₀ (by positivity)
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hcoef h₂
      (Real.sqrt_nonneg _) (by positivity)) (Real.sqrt_nonneg _)).trans hsmall

/-- The two smallness inequalities used to sum the binomial families. -/
theorem so_chain_summation_smallness {p C' γ : ℝ} (hp : 2 ≤ p) (hC : 1 ≤ C')
    (hsmall : 4 * Real.exp 1 * (24 * C' ^ (4 : ℕ)) * p * Real.sqrt γ ≤ 1) :
    24 * C' ^ (4 : ℕ) * Real.sqrt (2 * p * γ) ≤ 1 ∧ 128 * C' * Real.sqrt (p * γ) ≤ 1 :=
  so_chain_summation_smallness_of_one_le (one_le_two.trans hp) hC hsmall

/-- Close the large-order induction with the same constant as the preceding level. -/
theorem so_chain_close_constants {D E P Q : ℝ≥0∞} {q C' γ : ℝ}
    (hq : 1 ≤ q) (hC : 1 ≤ C') (hPQ : P ≤ 2 * Q)
    (hD : D ≤ ENNReal.ofReal (2 * C' ^ (4 : ℕ) * Real.sqrt (q * γ)) ^ q * Q)
    (hE : E ≤ 5 * (ENNReal.ofReal C' * ENNReal.ofReal (C' ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q * P)) :
    (2 : ℝ≥0∞) ^ (q - 1) * (D + E) ≤
      ENNReal.ofReal (24 * C' ^ (4 : ℕ) * Real.sqrt (q * γ)) ^ q * Q := by
  have hq₀ := zero_le_one.trans hq
  have hC₀ := zero_le_one.trans hC
  let a := ENNReal.ofReal (2 * C' ^ (4 : ℕ) * Real.sqrt (q * γ))
  let b := ENNReal.ofReal (C' ^ (2 : ℕ) * Real.sqrt (q * γ))
  have hC₁ : 1 ≤ (10 : ℝ≥0∞) * ENNReal.ofReal C' :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (ENNReal.one_le_ofReal.2 hC)
  have h₁ : 10 * ENNReal.ofReal C' * b ^ q ≤ (10 * ENNReal.ofReal C' * b) ^ q := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀]
    exact mul_le_mul' ((ENNReal.rpow_one _).symm.le.trans
      (ENNReal.rpow_le_rpow_of_exponent_le hC₁ hq)) le_rfl
  have h₂ : a + 10 * ENNReal.ofReal C' * b ≤
      ENNReal.ofReal (12 * C' ^ (4 : ℕ) * Real.sqrt (q * γ)) := by
    dsimp only [a, b]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 10 * C'),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hc : C' ^ (3 : ℕ) ≤ C' ^ (4 : ℕ) := by
      rw [show C' ^ (4 : ℕ) = C' ^ (3 : ℕ) * C' from pow_succ _ _]
      exact le_mul_of_one_le_right (pow_nonneg hC₀ _) hC
    calc
      _ = (2 * C' ^ (4 : ℕ) + 10 * C' ^ (3 : ℕ)) * Real.sqrt (q * γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hc]) (Real.sqrt_nonneg _)
  have h₃ : (2 : ℝ≥0∞) * ENNReal.ofReal (12 * C' ^ (4 : ℕ) * Real.sqrt (q * γ)) =
      ENNReal.ofReal (24 * C' ^ (4 : ℕ) * Real.sqrt (q * γ)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  calc
    _ ≤ (2 : ℝ≥0∞) ^ q * ((a ^ q + (10 * ENNReal.ofReal C' * b) ^ q) * Q) := by
      refine mul_le_mul'
        (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self _ zero_le_one)) ?_
      rw [add_mul]
      refine add_le_add hD (hE.trans ?_)
      have h := mul_le_mul' (le_refl (5 : ℝ≥0∞)) (mul_le_mul' le_rfl hPQ :
        ENNReal.ofReal C' * b ^ q * P ≤ ENNReal.ofReal C' * b ^ q * (2 * Q))
      exact h.trans ((le_of_eq (by
        rw [show (10 : ℝ≥0∞) = 5 * 2 by norm_num]
        ac_rfl) : _ ≤ (10 * ENNReal.ofReal C' * b ^ q) * Q).trans (mul_le_mul' h₁ le_rfl))
    _ ≤ (2 : ℝ≥0∞) ^ q * (ENNReal.ofReal (12 * C' ^ (4 : ℕ) * Real.sqrt (q * γ)) ^ q * Q) := by
      exact mul_le_mul' le_rfl (mul_le_mul' ((ENNReal.add_rpow_le_rpow_add _ _ hq).trans
        (ENNReal.rpow_le_rpow h₂ hq₀)) le_rfl)
    _ = _ := by rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq₀, h₃]

end AnomalousScaling.SecondOrder
