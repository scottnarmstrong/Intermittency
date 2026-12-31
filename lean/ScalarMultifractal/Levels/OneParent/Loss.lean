module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QuenchedIntermittency.Lower.Main.Constants
public import ScalarMultifractal.Levels.Parent.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ScalarMultifractal.Levels.Parent.GlobalTests

/-!
# The losses are smaller than every power of `3^L`

Source: `sections/07-levels.tex:96-99, 129-133` (proof of Proposition 7.5). With `L = ⌊√m⌋` and `k = ⌈log²(m + 1)⌉`
every power of `(m + 1) 3^k` is at most `3^{θL}` for large `m`, and every power of `m + 1` is at most `3^{ck}`.
-/

public section

open Filter Topology QuenchedIntermittency

namespace ScalarMultifractal.Levels.OneParent

open Parent

/-- `log (m + 1) → ∞`. -/
private theorem tendsto_log : Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem log_sq_le_prepDepth (m : ℕ) : Real.log ((m : ℝ) + 1) ^ 2 ≤ prepDepth m := Nat.le_ceil _

private theorem prepDepth_le (m : ℕ) : (prepDepth m : ℝ) ≤ Real.log ((m : ℝ) + 1) ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le

theorem tendsto_prepDepth : Tendsto prepDepth atTop atTop := by
  refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' _ ?_ tendsto_log)
  filter_upwards [tendsto_log.eventually_ge_atTop 1] with m h
  exact le_trans (by nlinarith) (log_sq_le_prepDepth m)

private theorem one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  linarith [Real.exp_one_lt_d9]

private theorem log_three_le : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

/-- **All losses are at most `3^{θL}`.** -/
theorem eventually_loss_le {A : ℝ} (hA : 1 ≤ A) (N K : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ m : ℕ in atTop, (A * ((m : ℝ) + 1) ^ N * 3 ^ prepDepth m) ^ K ≤ (3 : ℝ) ^ (θ * parentDepth m) := by
  have hx : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  set B : ℝ := K * (Real.log A + N + 4) + 2 * θ with hB
  have hA0 : 0 ≤ Real.log A := Real.log_nonneg hA
  have hB0 : 0 < B := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop (s := 1 / 2) 2 (by norm_num)).bound (show 0 < θ / B by positivity)
  filter_upwards [hx.eventually h, tendsto_log.eventually_ge_atTop 1] with m h h1
  set x : ℝ := (m : ℝ) + 1 with hxdef
  have hx0 : 0 < x := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.norm_of_nonneg (by positivity), Real.rpow_two, ← Real.sqrt_eq_rpow,
    div_mul_eq_mul_div, le_div_iff₀ hB0] at h
  have hs : Real.sqrt x ≤ Real.sqrt m + 1 := by
    rw [Real.sqrt_le_left (by positivity), hxdef]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m), Real.sqrt_nonneg (m : ℝ)]
  have hL : Real.sqrt x - 2 ≤ parentDepth m := by
    have := Nat.lt_floor_add_one (Real.sqrt m)
    unfold parentDepth
    linarith
  have hk := prepDepth_le m
  have h3 := one_le_log_three
  have h4 := log_three_le
  have hbase : 0 < A * x ^ N * 3 ^ prepDepth m := by positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_rpow (by norm_num),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  set ℓ := Real.log x
  have h5 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ h1
  have h6 : ℓ ≤ ℓ ^ 2 := le_self_pow₀ h1 two_ne_zero
  have h7 : (prepDepth m : ℝ) * Real.log 3 ≤ 4 * ℓ ^ 2 := by
    calc _ ≤ (ℓ ^ 2 + 1) * 2 := by gcongr
      _ ≤ _ := by linarith
  have h8 : Real.log A + N * ℓ + prepDepth m * Real.log 3 ≤ (Real.log A + N + 4) * ℓ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h5 hA0
    have := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) N)
    linarith
  calc _ ≤ K * ((Real.log A + N + 4) * ℓ ^ 2) := by gcongr
    _ ≤ θ * Real.sqrt x - 2 * θ := by
        have := mul_le_mul_of_nonneg_left h5 hθ.le
        rw [hB] at h
        nlinarith
    _ = θ * (Real.sqrt x - 2) := by ring
    _ ≤ θ * parentDepth m := by gcongr
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h3

/-- **The discarded fraction is small**: the factor `3^{xk}` with `x ≤ 1/(8Δ)` and the powers of `m + 1` are absorbed by the two small volumes. -/
theorem eventually_discard_le {A : ℝ} (hA : 1 ≤ A) (d N K : ℕ) {Δ : ℕ} (hΔ : 4 ≤ Δ) {x : ℝ} (hx : x ≤ 1 / (8 * Δ)) : ∀ᶠ m : ℕ in atTop,
    (A * ((m : ℝ) + 1) ^ N) ^ K * (3 : ℝ) ^ (x * ((prepDepth m : ℤ) : ℝ)) *
      (2 * d * (3 : ℝ) ^ (-lowS (prepDepth m)) + (1 / 3) ^ lowT Δ (prepDepth m)) ≤ 1 / 25 := by
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
  have hΔ4 : (4 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  set c : ℝ := 1 / (8 * Δ) with hc
  have hc0 : 0 < c := by positivity
  set D : ℝ := 25 * (6 * d + 9) with hD
  have hD0 : 0 < D := by positivity
  have hA0 : 0 ≤ Real.log A := Real.log_nonneg hA
  filter_upwards [tendsto_log.eventually_ge_atTop ((K * (Real.log A + N) + |Real.log D|) / c), tendsto_log.eventually_ge_atTop 1] with m h h1
  set y : ℝ := (m : ℝ) + 1 with hy
  have hy0 : 0 < y := by positivity
  set ℓ := Real.log y with hℓ
  set k := prepDepth m with hk
  have hkℓ : ℓ ^ 2 ≤ k := log_sq_le_prepDepth m
  have h3 (t : ℝ) : 0 < (3 : ℝ) ^ t := by positivity
  rw [div_le_iff₀ hc0] at h
  -- the two volumes
  have hS : (3 : ℝ) ^ (-lowS (k : ℤ)) ≤ 3 * (3 : ℝ) ^ (-(2 * c * k)) := by
    have h4 : (k : ℝ) / 8 - 1 ≤ lowS (k : ℤ) := by
      have : (k : ℤ) ≤ 8 * lowS (k : ℤ) + 8 := by unfold lowS; omega
      have : (k : ℝ) ≤ 8 * lowS (k : ℤ) + 8 := by exact_mod_cast this
      linarith
    have h5 : 2 * c ≤ 1 / 8 := by
      rw [hc]
      field_simp
      linarith
    rw [← Real.rpow_intCast]
    calc _ ≤ (3 : ℝ) ^ (1 + -(2 * c * k)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          have := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) k)
          linarith
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hT : (1 / 3 : ℝ) ^ lowT Δ (k : ℤ) ≤ 9 * (3 : ℝ) ^ (-(2 * c * k)) := by
    have h4 : (k : ℝ) / (4 * Δ) - 2 ≤ lowT Δ (k : ℤ) := by
      have h6 : k < 4 * Δ * (lowT Δ (k : ℤ) + 1) + 4 := by
        have e : lowT Δ (k : ℤ) = k / 4 / Δ := by
          unfold lowT
          congr 1
        have := Nat.lt_mul_div_succ (k / 4) (show 0 < Δ by omega)
        rw [← e] at this
        have h7 : k < 4 * (Δ * (lowT Δ (k : ℤ) + 1)) + 4 := by omega
        rwa [← mul_assoc] at h7
      have h7 : (k : ℝ) < 4 * Δ * (lowT Δ (k : ℤ) + 1) + 4 := by exact_mod_cast h6
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      nlinarith
    have e : (1 / 3 : ℝ) ^ lowT Δ (k : ℤ) = (3 : ℝ) ^ (-(lowT Δ (k : ℤ) : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    have e9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [e, e9, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have e2 : 2 * c * k = (k : ℝ) / (4 * Δ) := by rw [hc]; field_simp; ring
    rw [e2]
    linarith
  have hx' : (3 : ℝ) ^ (x * ((k : ℤ) : ℝ)) ≤ (3 : ℝ) ^ (c * k) := by
    rw [Int.cast_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  have hW : (A * y ^ N) ^ K * (3 : ℝ) ^ (-(c * k)) ≤ 1 / D := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_rpow (by norm_num), one_div, Real.log_inv]
    have h6 : (K * (Real.log A + N) + |Real.log D|) * ℓ ≤ c * k := by
      calc _ ≤ ℓ * c * ℓ := by gcongr
        _ = c * ℓ ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h7 : c * k ≤ c * k * Real.log 3 := le_mul_of_one_le_right (by positivity) one_le_log_three
    have h8 : K * (Real.log A + N * ℓ) + |Real.log D| ≤ (K * (Real.log A + N) + |Real.log D|) * ℓ := by
      have a1 : K * Real.log A ≤ K * Real.log A * ℓ := le_mul_of_one_le_right (by positivity) h1
      have a2 : |Real.log D| ≤ |Real.log D| * ℓ := le_mul_of_one_le_right (abs_nonneg _) h1
      linarith
    linarith [le_abs_self (Real.log D)]
  calc _ ≤ (A * y ^ N) ^ K * (3 : ℝ) ^ (c * k) * (2 * d * (3 * (3 : ℝ) ^ (-(2 * c * k))) + 9 * (3 : ℝ) ^ (-(2 * c * k))) := by gcongr
    _ = (6 * d + 9) * ((A * y ^ N) ^ K * ((3 : ℝ) ^ (c * k) * (3 : ℝ) ^ (-(2 * c * k)))) := by ring
    _ = (6 * d + 9) * ((A * y ^ N) ^ K * (3 : ℝ) ^ (-(c * k))) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 4
        ring
    _ ≤ (6 * d + 9) * (1 / D) := by gcongr
    _ = _ := by rw [hD]; field_simp

/-- **The remainder below the tested scales**: for `N = B m` scales with `B` large. -/
theorem exists_tail_le (β H : ℝ) : ∃ B : ℕ, ∀ m : ℕ, 1 ≤ m →
    ((5 / 6 : ℝ) ^ (B * m) * ((3 : ℝ) ^ (β * m) * (3 : ℝ) ^ (-(childScale m : ℝ) / 2))) ^ 2 ≤ 1 / 4 * (3 : ℝ) ^ (-(H * m)) := by
  obtain ⟨B, hB⟩ := exists_pow_lt_of_lt_one (show 0 < (3 : ℝ) ^ (-(β + 1 + (|H| + 1))) by positivity) (by norm_num : (5 / 6 : ℝ) < 1)
  refine ⟨B, fun m hm ↦ ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (5 / 6 : ℝ) ^ (B * m) ≤ (3 : ℝ) ^ (-(β + 1 + (|H| + 1)) * m) := by
    rw [pow_mul, Real.rpow_mul_natCast (by norm_num)]
    gcongr
  have h2 : (3 : ℝ) ^ (-(childScale m : ℝ) / 2) ≤ (3 : ℝ) ^ (m : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (parentDepth m : ℝ) ≤ m := by exact_mod_cast parentDepth_le m
    unfold childScale
    push_cast
    linarith
  calc _ ≤ ((3 : ℝ) ^ (-(β + 1 + (|H| + 1)) * m) * ((3 : ℝ) ^ (β * m) * (3 : ℝ) ^ (m : ℝ))) ^ 2 := by gcongr
    _ = (3 : ℝ) ^ (-(2 * (|H| + 1) * m)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        push_cast
        ring
    _ ≤ (3 : ℝ) ^ (-(2 : ℝ) + -(H * m)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self H) (by linarith : (0 : ℝ) ≤ m), mul_nonneg (abs_nonneg H) (by linarith : (0 : ℝ) ≤ m)]
    _ = (3 : ℝ) ^ (-(2 : ℝ)) * (3 : ℝ) ^ (-(H * m)) := Real.rpow_add (by norm_num) _ _
    _ ≤ _ := by
        gcongr
        rw [Real.rpow_neg (by norm_num), Real.rpow_ofNat]
        norm_num

end ScalarMultifractal.Levels.OneParent
