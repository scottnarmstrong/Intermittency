module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Scale estimates for the continuing marks (Step 4 of Lemma 9.2, `06:86`)

With `s > l_- - 3h` and `h ≥ 1`: if `x ≤ 3^{l_- - C h}` for every `C`, then `d x 3^{-(s-2)} → 0`
(`P[𝓔ᶜ] → 0`), and `3^{l_- - 1} ≤ x` gives `(√d + 2) 3^s ≤ x` once `h` is large. -/

public section

open Filter Topology

namespace IntermittentField

theorem gnsplit_strip_tendsto {D : ℝ} (hD : 0 ≤ D) {lm s h : ℕ → ℤ} {x : ℕ → ℝ} (hx0 : ∀ N, 0 ≤ x N)
    (hh : ∀ᶠ N in atTop, 1 ≤ h N) (hs : ∀ᶠ N in atTop, lm N - 3 * h N < s N)
    (hx : ∀ C : ℕ, ∀ᶠ N in atTop, x N ≤ (3 : ℝ) ^ (lm N - C * h N)) :
    Tendsto (fun N ↦ D * 2 * x N * (3 : ℝ) ^ (-(s N - 2))) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun N ↦ lt_of_lt_of_le ha (by
    have := hx0 N; positivity), fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * D + 1) by positivity) (by norm_num : (1 / 3 : ℝ) < 1)
  filter_upwards [hh, hs, hx (C + 4)] with N h1 h2 h3
  have hexp : lm N - ((C + 4 : ℕ) : ℤ) * h N + (-(s N - 2)) ≤ -(C : ℤ) := by
    have : ((C : ℤ) + 1) * 1 ≤ ((C : ℤ) + 1) * h N := mul_le_mul_of_nonneg_left h1 (by positivity)
    push_cast; linarith
  have h4 : x N * (3 : ℝ) ^ (-(s N - 2)) ≤ (1 / 3 : ℝ) ^ C := by
    calc x N * (3 : ℝ) ^ (-(s N - 2)) ≤ (3 : ℝ) ^ (lm N - ((C + 4 : ℕ) : ℤ) * h N) * (3 : ℝ) ^ (-(s N - 2)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (3 : ℝ) ^ (lm N - ((C + 4 : ℕ) : ℤ) * h N + (-(s N - 2))) := (zpow_add₀ (by norm_num) _ _).symm
      _ ≤ (3 : ℝ) ^ (-(C : ℤ)) := zpow_le_zpow_right₀ (by norm_num) hexp
      _ = (1 / 3 : ℝ) ^ C := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have h5 : 0 ≤ (1 / 3 : ℝ) ^ C := by positivity
  calc D * 2 * x N * (3 : ℝ) ^ (-(s N - 2)) = D * 2 * (x N * (3 : ℝ) ^ (-(s N - 2))) := by ring
    _ ≤ D * 2 * (1 / 3 : ℝ) ^ C := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ (2 * D + 1) * (1 / 3 : ℝ) ^ C := by nlinarith
    _ < ε := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hC

theorem gnsplit_sep_of_large (D : ℝ) {lm s h : ℕ → ℤ} (hhR : Tendsto (fun N ↦ (h N : ℝ)) atTop atTop)
    (hs : ∀ᶠ N in atTop, s N ≤ lm N - 2 * h N) :
    ∀ᶠ N in atTop, D * (3 : ℝ) ^ s N ≤ (3 : ℝ) ^ (lm N - 1) := by
  filter_upwards [hhR.eventually_ge_atTop (max D 1), hs] with N hN hsN
  have h1 : (1 : ℤ) ≤ h N := by
    have : (1 : ℝ) ≤ h N := (le_max_right _ _).trans hN
    exact_mod_cast this
  obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ 2 * h N - 1)
  have h2 : D ≤ (3 : ℝ) ^ (2 * h N - 1) := by
    rw [hz, zpow_natCast]
    have h3 : (z : ℝ) < 3 ^ z := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 3)
    have h4 : (h N : ℝ) ≤ z := by
      have : h N ≤ (z : ℤ) := by omega
      exact_mod_cast this
    linarith [(le_max_left D 1).trans hN]
  calc D * (3 : ℝ) ^ s N ≤ (3 : ℝ) ^ (2 * h N - 1) * (3 : ℝ) ^ (lm N - 2 * h N) :=
        mul_le_mul h2 (zpow_le_zpow_right₀ (by norm_num) hsN) (by positivity) (by positivity)
    _ = (3 : ℝ) ^ (lm N - 1) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring

end IntermittentField
