module

public import QuenchedIntermittency.Lower.Cells.Scales
import Mathlib.Algebra.Order.Floor.Ring

/-! # The discarded energy budget

For the strip and the bad base cells in `05-lower.tex:36`, the volume factors
give discounts of `3^(-s)` and `3^(-T)` respectively. The small-cube energy
bound uses exponents with the corresponding depths added to `m-m'`.
-/

public section

namespace QuenchedIntermittency

/-- The probability and boundary discounts in the small-cube energy estimate
give the two terms in the energy threshold of Theorem 3.1. -/
theorem qilowC_energy_discounts {k : ℤ} {Δ : ℕ} (hΔ : 4 ≤ Δ)
    (hk : 25 * (Δ : ℤ) ≤ k) {a : ℝ} (ha : a ≤ 1 / (12 * (Δ : ℝ))) :
    let s : ℝ := lowS k
    let T : ℝ := lowT Δ k
    (3 : ℝ) ^ (-s + a * s) ≤ (3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) ∧
    (3 : ℝ) ^ (-T + a * (k : ℝ)) ≤ (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ)))) := by
  intro s T
  have hk₀ : 0 ≤ k := by omega
  have hs : 0 ≤ s := by
    change (0 : ℝ) ≤ ((lowS k : ℤ) : ℝ)
    exact_mod_cast (Int.ediv_nonneg hk₀ (show (0 : ℤ) ≤ 8 by norm_num) : 0 ≤ lowS k)
  have hfloor : ⌊(k : ℝ) / 8⌋ = lowS k := by
    simpa only [Nat.cast_ofNat, Int.floor_intCast, lowS] using (Int.floor_div_natCast (k : ℝ) 8)
  have hΔr : (4 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hd : (0 : ℝ) < Δ := by linarith only [hΔr]
  have hquarter : a ≤ 1 / 4 := ha.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith only [hΔr]))
  constructor
  · rw [hfloor]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_right hquarter hs])
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hT := Int.cast_le (R := ℝ).2 (le_mul_lowT hΔ hk)
    push_cast at hT
    change (k : ℝ) ≤ 5 * (Δ : ℝ) * T at hT
    have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk₀
    have ha' := (le_div_iff₀ (show (0 : ℝ) < 12 * Δ by positivity)).1 ha
    have hmul := mul_le_mul_of_nonneg_right ha' hkR
    have hdiv : ((k : ℝ) / (10 * (Δ : ℝ))) * (10 * (Δ : ℝ)) = k :=
      div_mul_cancel₀ _ (by positivity)
    apply le_of_mul_le_mul_right _ hd
    linarith only [hT, hmul, hdiv, hkR]

end QuenchedIntermittency
