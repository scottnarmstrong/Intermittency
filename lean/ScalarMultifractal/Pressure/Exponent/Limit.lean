module

public import IntermittentField.Exponents.Existence.Fekete
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import IntermittentField.Exponents.Existence.Seq

/-!
# The exponent of an almost multiplicative sequence

`exists_tendsto_logb_div`: a nondecreasing sequence `S n ∈ (0, ∞)`, `n ≥ 2`, bounded below by a positive constant, with
`S (a + b) ≤ C (a + b + 3)^B S a S b`, has an exponent `ξ ≥ 0`, and `S n ≥ (n + 3)^{-C'} 3^{ξ n}` with
`C' = exexistFeketeC (max (log C) 0) B`, which depends on `C` and `B` only (`sections/06-pressure.tex:132`). Two
sequences comparable up to `C (n + 3)^B` have the same exponent (`tendsto_logb_div_of_comparable`).
-/

public section

open Filter Topology IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Exponent

/-- Along the powers of two, `f (2 a) ≤ 2 f a + A + B log (2 a + 3)` gives linear growth. -/
private theorem dyadic_le {f : ℕ → ℝ} {A B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → f (a + b) ≤ f a + f b + (A + B * Real.log ((a + b : ℕ) + 3))) (k : ℕ) :
    f (2 ^ (k + 1)) ≤ 2 ^ k * (max (f 2) 0 + A + 5 * B) - (A + B * (k + 5)) := by
  induction k with
  | zero => simp only [zero_add, pow_one, pow_zero, one_mul, Nat.cast_zero]; linarith [le_max_left (f 2) 0]
  | succ k ih =>
    have h2 : 2 ≤ 2 ^ (k + 1) := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_add_left 1 k)
    have h := hf _ _ h2 h2
    rw [← two_mul, ← pow_succ'] at h
    have hlog : Real.log ((2 ^ (k + 1 + 1) : ℕ) + 3) ≤ k + 4 := by
      have h3 : ((2 ^ (k + 1 + 1) : ℕ) : ℝ) + 3 ≤ 2 ^ (k + 4) := by
        have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        push_cast
        rw [show (2 : ℝ) ^ (k + 1 + 1) = 4 * 2 ^ k by ring, show (2 : ℝ) ^ (k + 4) = 16 * 2 ^ k by ring]
        linarith
      refine (Real.log_le_log (by positivity) h3).trans ?_
      rw [Real.log_pow]
      push_cast
      exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
    have h4 := mul_le_mul_of_nonneg_left hlog hB
    push_cast
    rw [show (2 : ℝ) ^ (k + 1) * (max (f 2) 0 + A + 5 * B) = 2 * (2 ^ k * (max (f 2) 0 + A + 5 * B)) by ring]
    linarith

/-- A nondecreasing almost subadditive sequence grows at most linearly. -/
private theorem le_linear {f : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → f (a + b) ≤ f a + f b + (A + B * Real.log ((a + b : ℕ) + 3)))
    (hmono : ∀ a b : ℕ, 2 ≤ a → a ≤ b → f a ≤ f b) {n : ℕ} (hn : 2 ≤ n) :
    f n ≤ (max (f 2) 0 + A + 5 * B) * n := by
  obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 n = k := ⟨_, rfl⟩
  have h1 : 2 ^ k ≤ n := hk ▸ Nat.pow_log_le_self 2 (by omega)
  have h2 : n ≤ 2 ^ (k + 1) := hk ▸ (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have h3 : (2 : ℝ) ^ k ≤ n := by exact_mod_cast h1
  have h4 : 0 ≤ max (f 2) 0 + A + 5 * B := by positivity
  have h5 : 0 ≤ A + B * (k + 5) := by positivity
  linarith [(hmono n _ hn h2).trans (dyadic_le hB hf k), mul_le_mul_of_nonneg_right h3 h4]

/-- **The exponent of an almost multiplicative sequence.** The exponent of the power of `n + 3` depends only on the
constants `C` and `B` of the joining inequality. -/
theorem exists_tendsto_logb_div {S : ℕ → ℝ≥0∞} {c C B : ℝ} (hc : 0 < c) (hC : 0 < C) (hB : 0 ≤ B)
    (hlow : ∀ n : ℕ, 2 ≤ n → ENNReal.ofReal c ≤ S n) (hfin : ∀ n : ℕ, 2 ≤ n → S n < ⊤)
    (hmono : ∀ a b : ℕ, 2 ≤ a → a ≤ b → S a ≤ S b)
    (hjoin : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
      S (a + b) ≤ ENNReal.ofReal (C * (((a : ℝ) + b) + 3) ^ B) * S a * S b) :
    ∃ ξ : ℝ, 0 ≤ ξ ∧ Tendsto (fun n : ℕ ↦ Real.logb 3 (S n).toReal / n) atTop (𝓝 ξ) ∧
      ∀ n : ℕ, 2 ≤ n → ENNReal.ofReal (((n : ℝ) + 3) ^ (-exexistFeketeC (max (Real.log C) 0) B) *
        (3 : ℝ) ^ (ξ * n)) ≤ S n := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpos (n : ℕ) (hn : 2 ≤ n) : 0 < S n := (ENNReal.ofReal_pos.2 hc).trans_le (hlow n hn)
  have hposR (n : ℕ) (hn : 2 ≤ n) : 0 < (S n).toReal := ENNReal.toReal_pos (hpos n hn).ne' (hfin n hn).ne
  have hf (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : Real.log (S (a + b)).toReal ≤ Real.log (S a).toReal +
      Real.log (S b).toReal + (max (Real.log C) 0 + B * Real.log ((a + b : ℕ) + 3)) := by
    have hx : (0 : ℝ) < (a : ℝ) + b + 3 := by positivity
    have hxB := mul_pos hC (Real.rpow_pos_of_pos hx B)
    have h := Real.log_le_log (hposR _ (by omega)) (ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin a ha).ne) (hfin b hb).ne) (hjoin a b ha hb))
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hxB.le,
      Real.log_mul (mul_pos hxB (hposR a ha)).ne' (hposR b hb).ne', Real.log_mul hxB.ne' (hposR a ha).ne',
      Real.log_mul hC.ne' (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx] at h
    push_cast
    linarith [le_max_left (Real.log C) 0]
  have hlin (n : ℕ) (hn : 2 ≤ n) := le_linear (le_max_right _ _) hB hf (fun a b ha hab ↦
    Real.log_le_log (hposR a ha) (ENNReal.toReal_mono (hfin b (ha.trans hab)).ne (hmono a b ha hab))) hn
  have hlog (n : ℕ) (hn : 2 ≤ n) : -|Real.log c| ≤ Real.log (S n).toReal := by
    have h := ENNReal.toReal_mono (hfin n hn).ne (hlow n hn)
    rw [ENNReal.toReal_ofReal hc.le] at h
    exact (neg_abs_le _).trans (Real.log_le_log hc h)
  set E := max (Real.log (S 2).toReal) 0 + max (Real.log C) 0 + 5 * B with hE
  have hE0 : 0 ≤ E := by positivity
  obtain ⟨L, hL, hLb⟩ := exexist_fekete (f := fun n ↦ Real.log (S n).toReal) (C := |Real.log c| + E)
      (le_max_right _ _) hB hf fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h1 := le_mul_of_one_le_right (abs_nonneg (Real.log c)) hn1
    have h2 := mul_nonneg hE0 (zero_le_one.trans hn1)
    exact abs_le.2 ⟨by linarith [hlog n hn], by linarith [hlin n hn, abs_nonneg (Real.log c)]⟩
  have hL0 : 0 ≤ L := by
    refine le_of_tendsto_of_tendsto (f := fun n : ℕ ↦ -|Real.log c| / n)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) hL ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right (hlog n hn) (Nat.cast_nonneg n)
  refine ⟨L / Real.log 3, by positivity, (hL.div_const (Real.log 3)).congr fun n ↦ ?_, fun n hn ↦ ?_⟩
  · rw [Real.logb, div_right_comm]
  · have hx : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    rw [ENNReal.ofReal_le_iff_le_toReal (hfin n hn).ne, ← Real.log_le_log_iff (by positivity) (hposR n hn),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hx, Real.log_rpow (by norm_num),
      show L / Real.log 3 * n * Real.log 3 = n * L by field_simp]
    linarith [hLb n hn]

/-- Two sequences comparable up to the factors `C (N k + 3)^B`, `N k → ∞`, have the same exponent with respect to the
depths `N k`. -/
theorem tendsto_logb_div_of_comparable {S S' : ℕ → ℝ≥0∞} {N : ℕ → ℝ} {C B ξ : ℝ} (hN : Tendsto N atTop atTop)
    (hC : 0 < C) (hS : ∀ᶠ k in atTop, 0 < S k ∧ S k < ⊤)
    (h1 : ∀ᶠ k in atTop, S k ≤ ENNReal.ofReal (C * (N k + 3) ^ B) * S' k)
    (h2 : ∀ᶠ k in atTop, S' k ≤ ENNReal.ofReal (C * (N k + 3) ^ B) * S k)
    (h : Tendsto (fun k ↦ Real.logb 3 (S k).toReal / N k) atTop (𝓝 ξ)) :
    Tendsto (fun k ↦ Real.logb 3 (S' k).toReal / N k) atTop (𝓝 ξ) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hz : Tendsto (fun k ↦ (Real.log C / N k + B * (Real.log (N k + 3) / N k)) / Real.log 3) atTop (𝓝 0) := by
    have h3 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-3) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (3 : ℝ) hN)
    have h4 : Tendsto (fun k ↦ Real.log (N k + 3) / N k) atTop (𝓝 0) := h3.congr fun k ↦ by simp
    simpa using (((tendsto_const_nhds (x := Real.log C)).div_atTop hN).add (h4.const_mul B)).div_const (Real.log 3)
  refine tendsto_of_tendsto_of_dist h (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ hz)
  filter_upwards [hS, h1, h2, hN.eventually_gt_atTop 0] with k hS h1 h2 hk
  have hx : 0 < N k + 3 := by positivity
  have hS' : 0 < S' k ∧ S' k < ⊤ :=
    ⟨pos_iff_ne_zero.2 fun h0 ↦ by simp [h0, hS.1.ne'] at h1,
      h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.2)⟩
  have hD := exexist_abs_log_sub_le (by positivity) hS hS' h1 h2
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx] at hD
  rw [Real.dist_eq, show Real.logb 3 (S k).toReal / N k - Real.logb 3 (S' k).toReal / N k =
      (Real.log (S k).toReal - Real.log (S' k).toReal) / (N k * Real.log 3) by
        unfold Real.logb; field_simp, abs_div, abs_of_pos (mul_pos hk hl3),
    show (Real.log C / N k + B * (Real.log (N k + 3) / N k)) / Real.log 3 =
      (Real.log C + B * Real.log (N k + 3)) / (N k * Real.log 3) by field_simp]
  gcongr

end ScalarMultifractal.Pressure.Exponent
