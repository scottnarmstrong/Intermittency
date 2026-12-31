module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import IntermittentField.Exponents.Existence.Fekete
import IntermittentField.Exponents.Existence.Seq

/-!
# The limit of `N⁻¹ log 𝒮_p(N)` from a joining inequality (08:230-236)

For a family of sequences `S e n ∈ (0, ∞)`, `n ≥ 2`, with the (e.B.moments) bound, the joining inequality
`S e (a + b) ≤ Cp (a + b + 3)^B S e a S e b` and `S e n ≤ D S e' n`, the limit `L = lim n⁻¹ log S e n`
exists, is the same for all `e`, and `log S e n ≥ n L - c log (n + 3)`, `c` depending only on `Cp` and `B`.
-/

public section

open Filter Topology

namespace IntermittentField

/-- The common limit of `n⁻¹ log S e n` and the lower bound, from (e.B.moments), the joining inequality
and the comparison of the members. -/
theorem exexist_limit_moments {E : Type*} {S : E → ℕ → ENNReal} {a E0 E1 Cp B D : ℝ}
    (ha : 0 ≤ a) (hE0 : 0 ≤ E0) (hE1 : 0 ≤ E1) (hCp : 0 < Cp) (hB : 0 ≤ B) (hD : 0 < D)
    (hmom : ∀ e (n : ℕ), 2 ≤ n → 0 < S e n ∧ S e n < ⊤ ∧
      |Real.log (S e n).toReal - a * (n - 2) * Real.log 3| ≤ E0 + E1 * (n - 2))
    (hjoin : ∀ e (a b : ℕ), 2 ≤ a → 2 ≤ b →
      S e (a + b) ≤ ENNReal.ofReal (Cp * (((a : ℝ) + b) + 3) ^ B) * S e a * S e b)
    (hcomp : ∀ e e' n, 2 ≤ n → S e n ≤ ENNReal.ofReal D * S e' n) (e₀ : E) :
    ∃ L : ℝ, ∀ e, Tendsto (fun n : ℕ ↦ Real.log (S e n).toReal / n) atTop (𝓝 L) ∧
      ∀ n : ℕ, 2 ≤ n → (n : ℝ) * L - exexistFeketeC (max (Real.log Cp) 0) B * Real.log (n + 3) ≤
        Real.log (S e n).toReal := by
  have hfin := fun e n hn ↦ (⟨(hmom e n hn).1, (hmom e n hn).2.1⟩ : 0 < S e n ∧ S e n < ⊤)
  have hpos : ∀ e n, 2 ≤ n → 0 < (S e n).toReal := fun e n hn ↦
    ENNReal.toReal_pos (hfin e n hn).1.ne' (hfin e n hn).2.ne
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have H : ∀ e, ∃ L : ℝ, Tendsto (fun n : ℕ ↦ Real.log (S e n).toReal / n) atTop (𝓝 L) ∧
      ∀ n : ℕ, 2 ≤ n → (n : ℝ) * L - exexistFeketeC (max (Real.log Cp) 0) B * Real.log (n + 3) ≤
        Real.log (S e n).toReal := fun e ↦ by
    refine exexist_fekete (A := max (Real.log Cp) 0) (B := B) (C := a * Real.log 3 + E0 + E1)
      (le_max_right _ _) hB (f := fun n ↦ Real.log (S e n).toReal) (fun a b ha hb ↦ ?_)
      (fun n hn ↦ ?_)
    · have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (hfin e a ha).2.ne) (hfin e b hb).2.ne) (hjoin e a b ha hb)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
      have hx : (0 : ℝ) < ((a : ℝ) + b + 3) := by positivity
      have h2 := Real.log_le_log (hpos e _ (by omega)) h1
      have hxB : 0 < Cp * (((a : ℝ) + b) + 3) ^ B := mul_pos hCp (Real.rpow_pos_of_pos hx _)
      rw [Real.log_mul (mul_pos hxB (hpos e a ha)).ne' (hpos e b hb).ne',
        Real.log_mul hxB.ne' (hpos e a ha).ne',
        Real.log_mul hCp.ne' (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx] at h2
      push_cast
      have := le_max_left (Real.log Cp) 0
      nlinarith [h2]
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      obtain ⟨l1, l2⟩ := abs_le.1 (hmom e n hn).2.2
      have t1 : a * (n - 2) * Real.log 3 ≤ a * Real.log 3 * n := by
        have : 0 ≤ a * Real.log 3 := mul_nonneg ha hl3
        nlinarith
      exact abs_le.2 ⟨by nlinarith [mul_nonneg (mul_nonneg ha (by linarith : (0 : ℝ) ≤ n - 2)) hl3],
        by nlinarith⟩
  choose L hL hLb using H
  have heq : ∀ e, L e = L e₀ := fun e ↦ by
    have hz : Tendsto (fun n : ℕ ↦ Real.log (S e n).toReal / n - Real.log (S e₀ n).toReal / n)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ Real.log D / n) ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hn0]
        exact div_le_div_of_nonneg_right (exexist_abs_log_sub_le hD (hfin e n hn) (hfin e₀ n hn)
          (hcomp e e₀ n hn) (hcomp e₀ e n hn)) hn0.le
      · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := tendsto_nhds_unique ((hL e).sub (hL e₀)) hz
    linarith
  exact ⟨L e₀, fun e ↦ ⟨heq e ▸ hL e, fun n hn ↦ heq e ▸ hLb e n hn⟩⟩

end IntermittentField
