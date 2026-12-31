module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The three bands of depths

`sections/06-pressure.tex:121` (Step 3 of the proof of Proposition 6.5(a)). The series `∑_j (j+1) 3^{-j} a_j` is split
at the depths `J` and `8m`. In the middle band the terms are summed with the factor `3^{βj}`, and for
`J ≥ B log₃(m+3)` with `B` large the sum absorbs any power of `m+3`; beyond `8m` the tail is geometric in `m`.
-/

public section

open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Depth

/-- `∑_n (n+1) r^n = (1-r)^{-2}` in `[0, ∞]`. -/
private theorem tsum_succ_mul_pow {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) * r ^ n) = ENNReal.ofReal (1 / (1 - r) ^ 2) := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have h := tsum_choose_mul_geometric_of_norm_lt_one 1 hr
  have hs := summable_choose_mul_geometric_of_norm_lt_one 1 hr
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, Nat.reduceAdd] at h hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs, h]

/-- `∑_j (j+1) 3^{-j} = 9/4`. -/
private theorem tsum_weight : ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ))) = ENNReal.ofReal (9 / 4) := by
  have h := tsum_succ_mul_pow (r := 3⁻¹) (by norm_num) (by norm_num)
  simp only [inv_pow] at h
  simp only [zpow_neg, zpow_natCast, h]
  norm_num

/-- The geometric tail of the third band. -/
private theorem tsum_tail_le (m : ℕ) :
    ∑' j : ℕ, (if 8 * m < j then ENNReal.ofReal (((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ))) *
      ENNReal.ofReal ((3 : ℝ) ^ (((m : ℝ) + j) / 2)) else 0) ≤
      ENNReal.ofReal (50 * ((m : ℝ) + 1) * (3 : ℝ) ^ (-(7 / 2 * (m : ℝ)))) := by
  set f : ℕ → ℝ≥0∞ := fun j ↦ if 8 * m < j then ENNReal.ofReal (((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ))) *
      ENNReal.ofReal ((3 : ℝ) ^ (((m : ℝ) + j) / 2)) else 0
  set q : ℝ := (3 : ℝ) ^ (-(1 / 2 : ℝ)) with hq
  have hq0 : 0 < q := by positivity
  have hq2 : q ^ 2 = 1 / 3 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
  have hq1 : q ≤ 3 / 5 := by nlinarith
  have hterm (i : ℕ) : f (i + 8 * m) ≤
      ENNReal.ofReal (8 * ((m : ℝ) + 1) * (3 : ℝ) ^ (-(7 / 2 * (m : ℝ)))) * ENNReal.ofReal (((i : ℝ) + 1) * q ^ i) := by
    simp only [f]
    split_ifs
    swap
    · exact zero_le
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (3 : ℝ) ^ (-((i + 8 * m : ℕ) : ℤ)) * (3 : ℝ) ^ (((m : ℝ) + (i + 8 * m : ℕ)) / 2) =
        (3 : ℝ) ^ (-(7 / 2 * (m : ℝ))) * q ^ i := by
      rw [hq, ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    rw [mul_assoc, e]
    have hi : (((i + 8 * m : ℕ) : ℝ) + 1) ≤ 8 * ((m : ℝ) + 1) * ((i : ℝ) + 1) := by
      push_cast
      nlinarith [mul_nonneg (m.cast_nonneg (α := ℝ)) (i.cast_nonneg (α := ℝ)), i.cast_nonneg (α := ℝ)]
    calc _ ≤ 8 * ((m : ℝ) + 1) * ((i : ℝ) + 1) * ((3 : ℝ) ^ (-(7 / 2 * (m : ℝ))) * q ^ i) :=
          mul_le_mul_of_nonneg_right hi (by positivity)
      _ = _ := by ring
  have hzero : ∑ i ∈ Finset.range (8 * m), f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by have := Finset.mem_range.1 hi; omega)
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (f := f) (k := 8 * m), hzero, zero_add]
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_succ_mul_pow hq0.le (by linarith), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h25 : 1 / (1 - q) ^ 2 ≤ 25 / 4 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
  calc _ ≤ 8 * ((m : ℝ) + 1) * (3 : ℝ) ^ (-(7 / 2 * (m : ℝ))) * (25 / 4) :=
        mul_le_mul_of_nonneg_left h25 (by positivity)
    _ = _ := by ring

/-- **Step 3, the split into three bands**, `j < J`, `J ≤ j ≤ 8m` and `j > 8m`. -/
theorem tsum_bands_le {a : ℕ → ℝ≥0∞} {X Y R Z : ℝ≥0∞} {β : ℝ} {J m : ℕ} (h₁ : ∀ j < J, a j ≤ X)
    (h₂ : ∀ j, J ≤ j → j ≤ 8 * m → a j ≤ Y * ENNReal.ofReal ((3 : ℝ) ^ (β * j)) + R)
    (h₃ : ∀ j, 8 * m < j → a j ≤ Z * ENNReal.ofReal ((3 : ℝ) ^ (((m : ℝ) + j) / 2))) :
    ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ))) * a j ≤
      ENNReal.ofReal (9 / 4) * X +
      Y * ∑' i : ℕ, ENNReal.ofReal ((((i + J : ℕ) : ℝ) + 1) * (3 : ℝ) ^ (-((1 - β) * ((i + J : ℕ) : ℝ)))) +
      ENNReal.ofReal (9 / 4) * R + Z * ENNReal.ofReal (50 * ((m : ℝ) + 1) * (3 : ℝ) ^ (-(7 / 2 * (m : ℝ)))) := by
  set w : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ))) with hw
  set v : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (((j : ℝ) + 1) * (3 : ℝ) ^ (-((1 - β) * (j : ℝ)))) with hv
  set t : ℕ → ℝ≥0∞ := fun j ↦ if 8 * m < j then w j * ENNReal.ofReal ((3 : ℝ) ^ (((m : ℝ) + j) / 2)) else 0
  have hwv (j : ℕ) : w j * ENNReal.ofReal ((3 : ℝ) ^ (β * j)) = v j := by
    rw [hw, hv]
    dsimp only
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
    congr 3; push_cast; ring
  have hlow : ∑ j ∈ Finset.range J, w j * a j ≤ ENNReal.ofReal (9 / 4) * X := by
    rw [← tsum_weight, ← ENNReal.tsum_mul_right]
    exact (Finset.sum_le_sum fun j hj ↦ mul_le_mul' le_rfl (h₁ j (Finset.mem_range.1 hj))).trans (ENNReal.sum_le_tsum _)
  have hhigh (i : ℕ) : w (i + J) * a (i + J) ≤ Y * v (i + J) + w (i + J) * R + Z * t (i + J) := by
    by_cases hj : 8 * m < i + J
    · refine le_trans ?_ le_add_self
      simp only [t, ite_eq_left hj]
      rw [mul_left_comm]
      exact mul_le_mul' le_rfl (h₃ _ hj)
    · refine le_trans ?_ le_self_add
      rw [← hwv, mul_left_comm, ← mul_add]
      exact mul_le_mul' le_rfl (h₂ _ (Nat.le_add_left _ _) (not_lt.1 hj))
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (f := fun j ↦ w j * a j) (k := J), add_assoc, add_assoc]
  refine add_le_add hlow ((ENNReal.tsum_le_tsum hhigh).trans ?_)
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, add_assoc]
  have hinj : Function.Injective fun i : ℕ ↦ i + J := add_left_injective J
  refine add_le_add le_rfl (add_le_add (mul_le_mul' ?_ le_rfl) (mul_le_mul' le_rfl ?_))
  · exact (ENNReal.tsum_comp_le_tsum_of_injective hinj w).trans_eq tsum_weight
  · exact (ENNReal.tsum_comp_le_tsum_of_injective hinj t).trans (tsum_tail_le m)

/-- **The choice of `B` and `m₁`**: for `J ≥ B log₃(m+3)` and `m ≥ m₁` the middle band absorbs `C (m+3)^C`, uniformly in
`β ≤ 1/2`. -/
theorem exists_band_threshold {C : ℝ} (hC : 0 ≤ C) : ∃ B : ℝ, 0 < B ∧ ∃ m₁ : ℕ, ∀ β ≤ (1 / 2 : ℝ), ∀ m J : ℕ, m₁ ≤ m →
    B * Real.logb 3 ((m : ℝ) + 3) ≤ J →
      ENNReal.ofReal (C * ((m : ℝ) + 3) ^ C) *
        ∑' i : ℕ, ENNReal.ofReal ((((i + J : ℕ) : ℝ) + 1) * (3 : ℝ) ^ (-((1 - β) * ((i + J : ℕ) : ℝ)))) ≤ 2⁻¹ := by
  set q : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h1q : 0 < 1 - q := by linarith
  refine ⟨4 * (C + 1), by positivity, ⌈8 * C / (1 - q)⌉₊, fun β hβ m J hm hJ ↦ ?_⟩
  have hM : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have hterm (i : ℕ) : ENNReal.ofReal ((((i + J : ℕ) : ℝ) + 1) * (3 : ℝ) ^ (-((1 - β) * ((i + J : ℕ) : ℝ)))) ≤
      ENNReal.ofReal (4 * q ^ J) * ENNReal.ofReal (q ^ i) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set x : ℝ := ((i + J : ℕ) : ℝ) with hx
    have hx0 : 0 ≤ x := Nat.cast_nonneg _
    have h1 : x + 1 ≤ 4 * (3 : ℝ) ^ (x / 4) := by
      have h := Real.add_one_le_exp (x / 4)
      have h' : Real.exp (x / 4) ≤ (3 : ℝ) ^ (x / 4) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        refine Real.exp_le_exp.2 (le_mul_of_one_le_left (by positivity) ?_)
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      linarith
    have h2 : (3 : ℝ) ^ (-((1 - β) * x)) ≤ (3 : ℝ) ^ (-(x / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have e : q ^ J * q ^ i = (3 : ℝ) ^ (-(x / 4)) := by
      rw [← pow_add, hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hx]
      congr 1; push_cast; ring
    calc _ ≤ 4 * (3 : ℝ) ^ (x / 4) * (3 : ℝ) ^ (-(x / 2)) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 4 * (q ^ J * q ^ i) := by rw [e, mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
      _ = _ := by ring
  have hqJ : q ^ J ≤ ((m : ℝ) + 3) ^ (-(C + 1)) := by
    have e : ((m : ℝ) + 3) ^ (-(C + 1)) = (3 : ℝ) ^ (Real.logb 3 ((m : ℝ) + 3) * (-(C + 1))) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hM]
    rw [e, hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hterm)).trans ?_
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) (summable_geometric_of_lt_one hq0.le hq1),
    tsum_geometric_of_lt_one hq0.le hq1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm8 : 8 * C / (1 - q) ≤ (m : ℝ) + 3 := by linarith [Nat.ceil_le.1 hm]
  rw [div_le_iff₀ h1q] at hm8
  have e : ((m : ℝ) + 3) ^ C * ((m : ℝ) + 3) ^ (-(C + 1)) = ((m : ℝ) + 3)⁻¹ := by
    rw [← Real.rpow_add hM, ← Real.rpow_neg_one]; congr 1; ring
  calc _ ≤ C * ((m : ℝ) + 3) ^ C * (4 * ((m : ℝ) + 3) ^ (-(C + 1)) * (1 - q)⁻¹) := by gcongr
    _ = 4 * C * (((m : ℝ) + 3) ^ C * ((m : ℝ) + 3) ^ (-(C + 1))) * (1 - q)⁻¹ := by ring
    _ ≤ _ := by
      rw [e, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
      linarith

/-- The depth `J_m = max {h, ⌈B log₃(m+3)⌉}` costs a power of `m+3`: `3^{J_m} ≤ 3^{h+1} (m+3)^B`. -/
theorem three_pow_bandDepth_le {B : ℝ} (hB : 0 ≤ B) (h m : ℕ) :
    (3 : ℝ) ^ max h ⌈B * Real.logb 3 ((m : ℝ) + 3)⌉₊ ≤ 3 ^ (h + 1) * ((m : ℝ) + 3) ^ B := by
  have hM : (1 : ℝ) ≤ (m : ℝ) + 3 := by linarith [m.cast_nonneg (α := ℝ)]
  have hl : 0 ≤ B * Real.logb 3 ((m : ℝ) + 3) := mul_nonneg hB (Real.logb_nonneg (by norm_num) hM)
  have hJ : ((max h ⌈B * Real.logb 3 ((m : ℝ) + 3)⌉₊ : ℕ) : ℝ) ≤ (h + 1 : ℕ) + Real.logb 3 ((m : ℝ) + 3) * B := by
    push_cast
    exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one hl, h.cast_nonneg (α := ℝ)])
  rw [← Real.rpow_natCast, ← Real.rpow_natCast 3 (h + 1)]
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ).trans_eq ?_
  rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]

end ScalarMultifractal.Oscillation.Depth
