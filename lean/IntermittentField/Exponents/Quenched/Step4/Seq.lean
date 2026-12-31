module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Step 4: the exponent of a sequence with a lower bound by the scale sum (08:304-308).
-/

public section

namespace IntermittentField

section
/-! ### Quenched exponents, Step 4: elementary asymptotics (08:304-308) -/
open Filter Topology

theorem quenched_log_div_tendsto : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 3) / N) atTop (𝓝 0) := by
  refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-3) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop)).congr fun N ↦ ?_
  simp only [Function.comp, pow_one]
  ring_nf

/-- A power of `s + 1` is dominated by `3^{s/4}`. -/
theorem quenched_pow_le_exp : ∃ B : ℝ, 0 < B ∧ ∀ s : ℕ, ((s : ℝ) + 1) ^ 12 ≤ B * (3 : ℝ) ^ ((s : ℝ) / 4) := by
  set c : ℝ := Real.log 3 / 4 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨(Nat.factorial 12 : ℝ) / c ^ 12 * Real.exp c, by positivity, fun s ↦ ?_⟩
  have h := Real.pow_div_factorial_le_exp (c * ((s : ℝ) + 1)) (by positivity) 12
  have e : (3 : ℝ) ^ ((s : ℝ) / 4) = Real.exp (c * s) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; rw [hc]; ring
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  rw [e]
  have h2 : Real.exp (c * ((s : ℝ) + 1)) = Real.exp c * Real.exp (c * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2] at h
  have hc12 : 0 < c ^ 12 := by positivity
  calc ((s : ℝ) + 1) ^ 12 = (c ^ 12 * ((s : ℝ) + 1) ^ 12) / c ^ 12 := by field_simp
    _ ≤ (Real.exp c * Real.exp (c * s) * (Nat.factorial 12 : ℝ)) / c ^ 12 := by gcongr
    _ = _ := by ring

end

section
/-! ### Quenched exponents, Step 4: the tail of the scale sum (08:305-306) -/

theorem quenched_tail_term {b : ℕ → ℝ} {A B γ ρ : ℝ} {j₁ j n M : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hγ4 : γ ≤ 1 / 4) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 3) (hj : j₁ ≤ j) (hn : M ≤ n)
    (hup : ∀ m, j₁ ≤ m → b m ≤ A * ((m : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * m))
    (hB' : ∀ s : ℕ, ((s : ℝ) + 1) ^ 12 ≤ B * (3 : ℝ) ^ ((s : ℝ) / 4)) :
    ρ ^ n * b (j + (n - 2)) ≤ (A * B * ((j : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * j)) * (3 : ℝ) ^ (-(M : ℝ) / 4) *
      ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n := by
  set s : ℕ := n - 2 with hs
  have hsn : (s : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h1 := hup (j + s) (by omega)
  have h2 : ((j + s : ℕ) : ℝ) + 3 ≤ ((j : ℝ) + 3) * ((s : ℝ) + 1) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have h3 : (((j + s : ℕ) : ℝ) + 3) ^ 12 ≤ ((j : ℝ) + 3) ^ 12 * (B * (3 : ℝ) ^ ((s : ℝ) / 4)) := by
    calc _ ≤ (((j : ℝ) + 3) * ((s : ℝ) + 1)) ^ 12 := pow_le_pow_left₀ (by positivity) h2 12
      _ = ((j : ℝ) + 3) ^ 12 * ((s : ℝ) + 1) ^ 12 := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact hB' s
  have h4 : (3 : ℝ) ^ (γ * ((j + s : ℕ) : ℝ)) = (3 : ℝ) ^ (γ * j) * (3 : ℝ) ^ (γ * s) := by
    rw [← Real.rpow_add (by norm_num)]; push_cast; ring_nf
  have h5 : ρ ^ n ≤ (3 : ℝ) ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ hρ0.le (by linarith) n
  have h6 : (3 : ℝ) ^ (-(n : ℝ)) * (3 : ℝ) ^ ((s : ℝ) / 4) * (3 : ℝ) ^ (γ * s) ≤
      (3 : ℝ) ^ (-(M : ℝ) / 4) * ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hMn : (M : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hG : 0 ≤ A * B * ((j : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * j) := by positivity
  calc ρ ^ n * b (j + s) ≤ ρ ^ n * (A * (((j + s : ℕ) : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * ((j + s : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (3 : ℝ) ^ (-(n : ℝ)) * (A * (((j : ℝ) + 3) ^ 12 * (B * (3 : ℝ) ^ ((s : ℝ) / 4))) *
        ((3 : ℝ) ^ (γ * j) * (3 : ℝ) ^ (γ * s))) := by
        rw [h4]
        gcongr
    _ = (A * B * ((j : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * j)) *
        ((3 : ℝ) ^ (-(n : ℝ)) * (3 : ℝ) ^ ((s : ℝ) / 4) * (3 : ℝ) ^ (γ * s)) := by ring
    _ ≤ (A * B * ((j : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * j)) *
        ((3 : ℝ) ^ (-(M : ℝ) / 4) * ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n) := mul_le_mul_of_nonneg_left h6 hG
    _ = _ := by ring

end

section
/-! ### Quenched exponents, Step 4: one scale of the lower bound (08:304-308) -/
open Filter Topology
open scoped ENNReal

theorem quenched_seq_one {b : ℕ → ℝ} {A B c K γ ρ : ℝ} {j₁ N M : ℕ} (hA : 0 < A) (hB : 0 < B) (hc : 0 < c)
    (hK : 0 < K) (hγ4 : γ ≤ 1 / 4) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 3)
    (hup : ∀ m, j₁ ≤ m → b m ≤ A * ((m : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * m))
    (hB' : ∀ s : ℕ, ((s : ℝ) + 1) ^ 12 ≤ B * (3 : ℝ) ^ ((s : ℝ) / 4))
    (hmono : ∀ n m, j₁ ≤ n → n ≤ m → b n ≤ b m) (hb0 : 0 ≤ b N) (hjN : j₁ + M ≤ N)
    (hlow : ENNReal.ofReal (c * (3 : ℝ) ^ (γ * ((N - M : ℕ) : ℝ)) / (((N - M : ℕ) : ℝ) + 3) ^ 24) ≤
      ENNReal.ofReal K * ∑' n : ℕ, ENNReal.ofReal (ρ ^ n * b (N - M + (n - 2))))
    (hM : (2 * K * A * B * (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ / c) * ((N : ℝ) + 3) ^ 36 ≤ (3 : ℝ) ^ ((M : ℝ) / 4)) :
    c * (3 : ℝ) ^ (γ * ((N - M : ℕ) : ℝ)) / (((N - M : ℕ) : ℝ) + 3) ^ 24 ≤ 2 * K * (b N / (1 - ρ)) := by
  set j : ℕ := N - M with hj
  have hjM : j + M = N := by omega
  set r : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set G : ℝ := (A * B * ((j : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * j)) * (3 : ℝ) ^ (-(M : ℝ) / 4) with hG
  have hG0 : 0 ≤ G := by positivity
  have hρ1 : ρ < 1 := by linarith
  have hterm : ∀ n : ℕ, ENNReal.ofReal (ρ ^ n * b (j + (n - 2))) ≤
      ENNReal.ofReal (b N * ρ ^ n) + ENNReal.ofReal (G * r ^ n) := by
    intro n
    by_cases hn : n ≤ M + 2
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hmono _ _ (by omega) (by omega)) (by positivity)
    · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
      exact quenched_tail_term hA hB hγ4 hρ0 hρ (by omega) (by omega) hup hB'
  have hsum : ∑' n : ℕ, ENNReal.ofReal (ρ ^ n * b (j + (n - 2))) ≤
      ENNReal.ofReal (b N * (1 - ρ)⁻¹) + ENNReal.ofReal (G * (1 - r)⁻¹) := by
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_add]
    refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
        ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left _), tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1]
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left _), tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
  have hX0 : 0 ≤ b N * (1 - ρ)⁻¹ := mul_nonneg hb0 (inv_nonneg.2 (by linarith))
  have hY0 : 0 ≤ G * (1 - r)⁻¹ := mul_nonneg hG0 (inv_nonneg.2 (by linarith))
  have h1 := hlow.trans (mul_le_mul' le_rfl hsum)
  rw [← ENNReal.ofReal_add hX0 hY0, ← ENNReal.ofReal_mul hK.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  set L : ℝ := c * (3 : ℝ) ^ (γ * (j : ℝ)) / ((j : ℝ) + 3) ^ 24 with hL
  have hL0 : 0 < L := by positivity
  -- the tail is at most `L / 2`
  have hjN' : ((j : ℝ) + 3) ≤ (N : ℝ) + 3 := by
    have : (j : ℝ) ≤ N := by exact_mod_cast (by omega : j ≤ N)
    linarith
  have hj3 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
  have hM3 : (0 : ℝ) < (3 : ℝ) ^ ((M : ℝ) / 4) := by positivity
  have h3M : (3 : ℝ) ^ (-(M : ℝ) / 4) = ((3 : ℝ) ^ ((M : ℝ) / 4))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
  have hY : K * (G * (1 - r)⁻¹) ≤ L / 2 := by
    have e1 : (2 * K * A * B * (1 - r)⁻¹ / c) * ((j : ℝ) + 3) ^ 36 ≤ (3 : ℝ) ^ ((M : ℝ) / 4) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj3.le hjN' 36) (by positivity)) hM
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at e1
    have e2 : K * (G * (1 - r)⁻¹) = K * A * B * (1 - r)⁻¹ * ((j : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * j) *
        ((3 : ℝ) ^ ((M : ℝ) / 4))⁻¹ := by rw [hG, h3M]; ring
    rw [e2, hL]
    have : K * A * B * (1 - r)⁻¹ * ((j : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * j) * ((3 : ℝ) ^ ((M : ℝ) / 4))⁻¹ =
        (3 : ℝ) ^ (γ * j) / ((j : ℝ) + 3) ^ 24 *
          (K * A * B * (1 - r)⁻¹ * ((j : ℝ) + 3) ^ 36 / (3 : ℝ) ^ ((M : ℝ) / 4)) := by
      field_simp
    rw [this]
    have e3 : K * A * B * (1 - r)⁻¹ * ((j : ℝ) + 3) ^ 36 / (3 : ℝ) ^ ((M : ℝ) / 4) ≤ c / 2 := by
      rw [div_le_iff₀ hM3]
      have : 2 * (K * A * B * (1 - r)⁻¹ * ((j : ℝ) + 3) ^ 36) ≤ (3 : ℝ) ^ ((M : ℝ) / 4) * c := by
        calc _ = 2 * K * A * B * (1 - r)⁻¹ * ((j : ℝ) + 3) ^ 36 := by ring
          _ ≤ _ := e1
      linarith
    calc _ ≤ (3 : ℝ) ^ (γ * j) / ((j : ℝ) + 3) ^ 24 * (c / 2) := by gcongr
      _ = c * (3 : ℝ) ^ (γ * j) / ((j : ℝ) + 3) ^ 24 / 2 := by ring
  rw [mul_add] at h1
  have : L ≤ K * (b N * (1 - ρ)⁻¹) + L / 2 := h1.trans (by linarith [hY])
  have e4 : 2 * K * (b N / (1 - ρ)) = 2 * (K * (b N * (1 - ρ)⁻¹)) := by rw [div_eq_mul_inv]; ring
  rw [e4]; linarith

end

section
/-! ### Quenched exponents, Step 4: the lower bound at one `N` (08:304-308) -/
open Filter Topology
open scoped ENNReal

/-- `M = ⌈4 log_3 X⌉` satisfies `X ≤ 3^{M/4}`, `3^M ≤ 3 X^4` and `M < 4 log_3 X + 1`. -/
theorem quenched_ceil_pow {X : ℝ} (hX : 1 ≤ X) :
    X ≤ (3 : ℝ) ^ ((⌈4 * Real.logb 3 X⌉₊ : ℝ) / 4) ∧ (3 : ℝ) ^ (⌈4 * Real.logb 3 X⌉₊ : ℝ) ≤ 3 * X ^ 4 ∧
      (⌈4 * Real.logb 3 X⌉₊ : ℝ) < 4 * Real.logb 3 X + 1 := by
  have hX0 : 0 < X := by linarith
  have h0 : 0 ≤ 4 * Real.logb 3 X := by have := Real.logb_nonneg (b := 3) (by norm_num) hX; positivity
  have h1 : (⌈4 * Real.logb 3 X⌉₊ : ℝ) < 4 * Real.logb 3 X + 1 := Nat.ceil_lt_add_one h0
  refine ⟨?_, ?_, h1⟩
  · calc X = (3 : ℝ) ^ (4 * Real.logb 3 X / 4) := by
          rw [mul_div_cancel_left₀ _ (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hX0]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (Nat.le_ceil _) (by norm_num))
  · calc (3 : ℝ) ^ (⌈4 * Real.logb 3 X⌉₊ : ℝ) ≤ (3 : ℝ) ^ (4 * Real.logb 3 X + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
      _ = 3 * ((3 : ℝ) ^ Real.logb 3 X) ^ 4 := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (4 : ℝ), Real.rpow_mul (by norm_num)]
          norm_num; ring
      _ = _ := by rw [Real.rpow_logb (by norm_num) (by norm_num) hX0]

theorem quenched_seq_N {b : ℕ → ℝ} {A B c K γ ρ Λ : ℝ} {j₁ N M : ℕ} (hA : 0 < A) (hB : 0 < B) (hc : 0 < c)
    (hK : 0 < K) (hγ0 : 0 < γ) (hγ4 : γ ≤ 1 / 4) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 3) (hΛ : 0 < Λ)
    (hup : ∀ m, j₁ ≤ m → b m ≤ A * ((m : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * m))
    (hB' : ∀ s : ℕ, ((s : ℝ) + 1) ^ 12 ≤ B * (3 : ℝ) ^ ((s : ℝ) / 4))
    (hmono : ∀ n m, j₁ ≤ n → n ≤ m → b n ≤ b m) (hb0 : 0 ≤ b N) (hjN : j₁ + M ≤ N)
    (hlow : ENNReal.ofReal (c * (3 : ℝ) ^ (γ * ((N - M : ℕ) : ℝ)) / (((N - M : ℕ) : ℝ) + 3) ^ 24) ≤
      ENNReal.ofReal K * ∑' n : ℕ, ENNReal.ofReal (ρ ^ n * b (N - M + (n - 2))))
    (hΛ' : 2 * K * A * B * (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ / c ≤ Λ)
    (hM3 : Λ * ((N : ℝ) + 3) ^ 36 ≤ (3 : ℝ) ^ ((M : ℝ) / 4))
    (hMX : (3 : ℝ) ^ (M : ℝ) ≤ 3 * (Λ * ((N : ℝ) + 3) ^ 36) ^ 4) :
    c / (9 * K * Λ ^ 4) * (3 : ℝ) ^ (γ * N) / ((N : ℝ) + 3) ^ 168 ≤ b N := by
  have key := quenched_seq_one hA hB hc hK hγ4 hρ0 hρ hup hB' hmono hb0 hjN hlow
    (le_trans (mul_le_mul_of_nonneg_right hΛ' (by positivity)) hM3)
  set j : ℕ := N - M with hj
  have hjM : j + M = N := by omega
  set P : ℝ := (N : ℝ) + 3 with hP
  have hP0 : 0 < P := by positivity
  have hjP : (j : ℝ) + 3 ≤ P := by
    have : (j : ℝ) ≤ N := by exact_mod_cast (by omega : j ≤ N)
    linarith
  have hj3 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
  set X : ℝ := Λ * P ^ 36 with hX
  have hX0 : 0 < X := by positivity
  set t : ℝ := (3 : ℝ) ^ (γ * (j : ℝ)) with ht
  have ht0 : 0 < t := by positivity
  have e1 : (3 : ℝ) ^ (γ * (N : ℝ)) ≤ t * (3 * X ^ 4) := by
    calc (3 : ℝ) ^ (γ * (N : ℝ)) ≤ t * (3 : ℝ) ^ (M : ℝ) := by
          rw [ht, ← Real.rpow_add (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have : (N : ℝ) = j + M := by exact_mod_cast hjM.symm
          have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
          have hγ1 : γ ≤ 1 := hγ4.trans (by norm_num)
          rw [this, mul_add]
          exact add_le_add_right (mul_le_of_le_one_left hM0 hγ1) _
      _ ≤ _ := mul_le_mul_of_nonneg_left hMX ht0.le
  have h24 : ((j : ℝ) + 3) ^ 24 ≤ P ^ 24 := pow_le_pow_left₀ hj3.le hjP 24
  have hbN : (1 - ρ) / (2 * K) * (c * t / ((j : ℝ) + 3) ^ 24) ≤ b N := by
    calc _ ≤ (1 - ρ) / (2 * K) * (2 * K * (b N / (1 - ρ))) :=
          mul_le_mul_of_nonneg_left key (by have : ρ < 1 := by linarith
                                            have : 0 < 1 - ρ := by linarith
                                            positivity)
      _ = b N := by
          have : 1 - ρ ≠ 0 := by intro h; linarith
          field_simp
  refine le_trans ?_ hbN
  -- `c 3^{γN} / P^24 ≤ (c t / (j+3)^24) * (3 X^4)`
  have hL : c * (3 : ℝ) ^ (γ * (N : ℝ)) / P ^ 24 ≤ c * t / ((j : ℝ) + 3) ^ 24 * (3 * X ^ 4) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc c * (3 : ℝ) ^ (γ * (N : ℝ)) * ((j : ℝ) + 3) ^ 24 ≤ c * (t * (3 * X ^ 4)) * ((j : ℝ) + 3) ^ 24 := by gcongr
      _ ≤ c * (t * (3 * X ^ 4)) * P ^ 24 := by gcongr
      _ = _ := by ring
  have hQ : 0 < 3 * X ^ 4 := by positivity
  have h5 : c * (3 : ℝ) ^ (γ * (N : ℝ)) / P ^ 24 / (3 * X ^ 4) ≤ c * t / ((j : ℝ) + 3) ^ 24 := by
    rw [div_le_iff₀ hQ]; exact hL
  have h6 : c / (9 * K * Λ ^ 4) * (3 : ℝ) ^ (γ * N) / P ^ 168 =
      (2 / 3) / (2 * K) * (c * (3 : ℝ) ^ (γ * (N : ℝ)) / P ^ 24 / (3 * X ^ 4)) := by
    rw [hX]; field_simp; ring
  rw [h6]
  have h7 : 2 / 3 ≤ 1 - ρ := by linarith
  calc _ ≤ (1 - ρ) / (2 * K) * (c * (3 : ℝ) ^ (γ * (N : ℝ)) / P ^ 24 / (3 * X ^ 4)) := by gcongr
    _ ≤ _ := by gcongr

end

section
/-! ### Quenched exponents, Step 4: the exponent of a sequence with a lower bound by the scale sum (08:304-308) -/
open Filter Topology
open scoped ENNReal

theorem quenched_seq_lower {b : ℕ → ℝ} {A c K γ ρ : ℝ} {j₁ : ℕ} (hA : 0 < A) (hc : 0 < c) (hK : 0 < K)
    (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 3) (hb0 : ∀ n, 0 ≤ b n)
    (hup : ∀ n, j₁ ≤ n → b n ≤ A * ((n : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * n))
    (hmono : ∀ n m, j₁ ≤ n → n ≤ m → b n ≤ b m)
    (hlow : ∀ j : ℕ, j₁ ≤ j → ENNReal.ofReal (c * (3 : ℝ) ^ (γ * (j : ℝ)) / ((j : ℝ) + 3) ^ 24) ≤
      ENNReal.ofReal K * ∑' n : ℕ, ENNReal.ofReal (ρ ^ n * b (j + (n - 2)))) :
    Tendsto (fun N : ℕ ↦ Real.logb 3 (b N) / N) atTop (𝓝 γ) := by
  obtain ⟨B, hB, hB'⟩ := quenched_pow_le_exp
  set Λ : ℝ := max 1 (2 * K * A * B * (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ / c) with hΛ
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hΛ0 : 0 < Λ := by linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hX1 : ∀ N : ℕ, 1 ≤ Λ * ((N : ℝ) + 3) ^ 36 := fun N ↦ by
    have : 1 ≤ ((N : ℝ) + 3) ^ 36 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
    nlinarith
  have hlogb : ∀ N : ℕ, Real.logb 3 (Λ * ((N : ℝ) + 3) ^ 36) =
      Real.logb 3 Λ + 36 * Real.logb 3 ((N : ℝ) + 3) := fun N ↦ by
    rw [Real.logb_mul hΛ0.ne' (by positivity), Real.logb_pow]; push_cast; ring
  -- `M N = o(N)`
  have hMo : ∀ᶠ N : ℕ in atTop, j₁ + ⌈4 * Real.logb 3 (Λ * ((N : ℝ) + 3) ^ 36)⌉₊ ≤ N := by
    have h1 : Tendsto (fun N : ℕ ↦ ((j₁ : ℝ) + 2 + 4 * Real.logb 3 Λ) / N +
        144 / Real.log 3 * (Real.log ((N : ℝ) + 3) / N)) atTop (𝓝 (0 + 144 / Real.log 3 * 0)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds.mul quenched_log_div_tendsto)
    rw [mul_zero, add_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)), eventually_gt_atTop 0] with N hN hN0
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    have e : ((j₁ : ℝ) + 2 + 4 * Real.logb 3 Λ) / N + 144 / Real.log 3 * (Real.log ((N : ℝ) + 3) / N) =
        ((j₁ : ℝ) + 2 + 4 * Real.logb 3 Λ + 144 * Real.logb 3 ((N : ℝ) + 3)) / N := by
      simp only [Real.logb]; field_simp
    rw [e, div_lt_one hN0'] at hN
    have h2 := (quenched_ceil_pow (hX1 N)).2.2
    rw [hlogb] at h2
    have : ((j₁ + ⌈4 * Real.logb 3 (Λ * ((N : ℝ) + 3) ^ 36)⌉₊ : ℕ) : ℝ) < N := by
      push_cast; rw [hlogb]; linarith
    exact_mod_cast this.le
  -- the lower bound
  have hlow' : ∀ᶠ N : ℕ in atTop, c / (9 * K * Λ ^ 4) * (3 : ℝ) ^ (γ * N) / ((N : ℝ) + 3) ^ 168 ≤ b N := by
    filter_upwards [hMo] with N hN
    obtain ⟨h1, h2, -⟩ := quenched_ceil_pow (hX1 N)
    exact quenched_seq_N hA hB hc hK hγ hγ4 hρ0 hρ hΛ0 hup hB' hmono (hb0 N) hN (hlow _ (by omega))
      (le_max_right _ _) (h1.trans_eq' rfl |>.trans_eq rfl) h2
  -- the logarithms
  set c₁ : ℝ := c / (9 * K * Λ ^ 4) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hbpos : ∀ᶠ N : ℕ in atTop, 0 < b N := by
    filter_upwards [hlow'] with N hN
    exact lt_of_lt_of_le (by positivity) hN
  have hlo : ∀ᶠ N : ℕ in atTop, Real.logb 3 c₁ / N + γ - 168 / Real.log 3 * (Real.log ((N : ℝ) + 3) / N) ≤
      Real.logb 3 (b N) / N := by
    filter_upwards [hlow', hbpos, eventually_gt_atTop 0] with N hN hb hN0
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    have h1 : Real.logb 3 (c₁ * (3 : ℝ) ^ (γ * N) / ((N : ℝ) + 3) ^ 168) ≤ Real.logb 3 (b N) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hN
    have h2 : Real.logb 3 (c₁ * (3 : ℝ) ^ (γ * N) / ((N : ℝ) + 3) ^ 168) =
        Real.logb 3 c₁ + γ * N - 168 * Real.logb 3 ((N : ℝ) + 3) := by
      rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul hc₁0.ne' (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow]; push_cast; ring
    rw [h2] at h1
    have h3 : Real.logb 3 c₁ / N + γ - 168 / Real.log 3 * (Real.log ((N : ℝ) + 3) / N) =
        (Real.logb 3 c₁ + γ * N - 168 * Real.logb 3 ((N : ℝ) + 3)) / N := by
      simp only [Real.logb]; field_simp
    rw [h3]
    exact div_le_div_of_nonneg_right h1 hN0'.le
  have hhi : ∀ᶠ N : ℕ in atTop, Real.logb 3 (b N) / N ≤
      Real.logb 3 A / N + γ + 12 / Real.log 3 * (Real.log ((N : ℝ) + 3) / N) := by
    filter_upwards [hbpos, eventually_ge_atTop j₁, eventually_gt_atTop 0] with N hb hN hN0
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    have h1 : Real.logb 3 (b N) ≤ Real.logb 3 (A * ((N : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * N)) :=
      Real.logb_le_logb_of_le (by norm_num) hb (hup N hN)
    have h2 : Real.logb 3 (A * ((N : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * N)) =
        Real.logb 3 A + 12 * Real.logb 3 ((N : ℝ) + 3) + γ * N := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul hA.ne' (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow]; push_cast; ring
    rw [h2] at h1
    have h3 : Real.logb 3 A / N + γ + 12 / Real.log 3 * (Real.log ((N : ℝ) + 3) / N) =
        (Real.logb 3 A + 12 * Real.logb 3 ((N : ℝ) + 3) + γ * N) / N := by
      simp only [Real.logb]; field_simp; ring
    rw [h3]
    exact div_le_div_of_nonneg_right h1 hN0'.le
  have hT : Tendsto (fun N : ℕ ↦ (1 : ℝ) / N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 3) / N) atTop (𝓝 0) := quenched_log_div_tendsto
  have hTc : ∀ a : ℝ, Tendsto (fun N : ℕ ↦ a / N) atTop (𝓝 0) := fun a ↦
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ hlo hhi
  · have := ((hTc (Real.logb 3 c₁)).add (tendsto_const_nhds (x := γ))).sub (hL.const_mul (168 / Real.log 3))
    simpa using this
  · have := ((hTc (Real.logb 3 A)).add (tendsto_const_nhds (x := γ))).add (hL.const_mul (12 / Real.log 3))
    simpa using this

end

end IntermittentField
