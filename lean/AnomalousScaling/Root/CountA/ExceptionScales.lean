module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Number of exceptional scales

In `sections/07-root.tex:375,395`, the transfer can fail only when
the shell column outgrows a geometric function of the distance in scale.
-/

public section

namespace AnomalousScaling.Root

/-- A fixed finite set contains all positive distances at which the
geometric cutoff can fail. The same logarithm is used for its card budget
and the exceptional-event moment. -/
theorem exists_countA_exception_scales {m t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ∃ J : Finset ℤ,
      (∀ j : ℤ, 0 < j → t * (3 : ℝ) ^ (s * (j : ℝ)) < m → j ∈ J) ∧
      (J.card : ℝ) ≤
        (s * Real.log 3)⁻¹ * (if t < m then Real.log (1 + m / t) else 0) := by
  by_cases hm : t < m
  swap
  · rw [ite_eq_right hm, mul_zero]
    refine ⟨∅, ?_, by simp⟩
    intro j hj hbad
    have hpow : 1 ≤ (3 : ℝ) ^ (s * (j : ℝ)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hs.le (by exact_mod_cast hj.le))
    exact (hm ((le_mul_of_one_le_right ht.le hpow).trans_lt hbad)).elim
  rw [ite_eq_left hm]
  let L := (s * Real.log 3)⁻¹ * Real.log (1 + m / t)
  have hden : 0 < s * Real.log 3 := mul_pos hs (Real.log_pos (by norm_num))
  have hmpos : 0 < m := ht.trans hm
  have hratio : 1 < m / t := (one_lt_div ht).2 hm
  have hlog : 0 ≤ Real.log (1 + m / t) := Real.log_nonneg (by linarith only [hratio])
  have hL : 0 ≤ L := mul_nonneg (inv_nonneg.2 hden.le) hlog
  let J := Finset.Icc 1 ⌊L⌋
  refine ⟨J, ?_, ?_⟩
  · intro j hj hjm
    have hjm' : (3 : ℝ) ^ (s * (j : ℝ)) < m / t := by
      exact (lt_div_iff₀' ht).2 hjm
    have hh := Real.log_lt_log (Real.rpow_pos_of_pos three_pos _) hjm'
    rw [Real.log_rpow three_pos] at hh
    have hl := Real.log_le_log (div_pos hmpos ht)
      (le_add_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num) : m / t ≤ 1 + m / t)
    have hjL : (j : ℝ) ≤ L := by
      dsimp only [L]
      rw [inv_mul_eq_div, le_div_iff₀ hden]
      nlinarith only [hh, hl]
    exact Finset.mem_Icc.2 ⟨by omega, Int.le_floor.2 hjL⟩
  · have hf : 0 ≤ ⌊L⌋ := Int.floor_nonneg.2 hL
    have hc : J.card = ⌊L⌋.toNat := by
      simp only [J, Int.card_Icc]
      congr 1
      omega
    rw [hc, ← Int.cast_natCast, Int.toNat_of_nonneg hf]
    exact Int.floor_le L

end AnomalousScaling.Root
