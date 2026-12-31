module

public import LagrangianIntermittency.Invariance.Parameters.Defs

/-! # The parameters of §13: elementary bounds

The numerical consequences of the choices `10:47` that the proof of Proposition `p.clt` uses:
`k ≥ ½γ^{-1/16}`, `k² ≤ γ^{-1/8}`, `9^{n-n₁} ≤ k^{2/15}`, `3^{n-n₁} ≤ γ^{-1/240}`, `n+K+1 ≤ m-3`,
`3^K ≤ 3γ^{-1/24}`, `9^{K+1} ≤ 81γ^{-1/12}`, `N ≤ γ^{-1/500}`, `N ≤ 3^{K/2}`, `9^{n-n₂} ≤ N^{1/2}`,
`3^{n-n₂} ≤ γ^{-1/2000}`, and `3^{7k₀/4} ≥ 4s₊` with `k₀` minimal. -/

public section

namespace LagrangianIntermittency.Invariance

open Real

/-- `k₀` is the least integer `≥ 0` with `3^{7k₀/4} ≥ 4 s₊` (`10:39`). -/
theorem ltpar_k0_spec {sp : ℝ} (hsp : 0 < sp) :
    4 * sp ≤ (3 : ℝ) ^ ((7 : ℝ) * ltpar_k0 sp / 4) ∧
      ∀ j : ℕ, 4 * sp ≤ (3 : ℝ) ^ ((7 : ℝ) * j / 4) → ltpar_k0 sp ≤ j := by
  have h3 : (1 : ℝ) < 3 := by norm_num
  have hx : 0 < 4 * sp := by positivity
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [← Real.logb_le_iff_le_rpow h3 hx]
    have := Nat.le_ceil ((4 / 7) * logb 3 (4 * sp))
    unfold ltpar_k0
    linarith
  · rw [← Real.logb_le_iff_le_rpow h3 hx] at hj
    refine Nat.ceil_le.2 ?_
    linarith


private theorem ltpar_three_pow_floor {x a : ℝ} (hx : 1 ≤ x) (ha : 0 < a) :
    (3 : ℝ) ^ ⌊logb 3 x / a⌋₊ ≤ x ^ (1 / a) := by
  have hy : 0 ≤ logb 3 x / a := div_nonneg (Real.logb_nonneg (by norm_num) hx) ha.le
  rw [← Real.rpow_natCast]
  calc (3 : ℝ) ^ (⌊logb 3 x / a⌋₊ : ℝ) ≤ (3 : ℝ) ^ (logb 3 x / a) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hy)
    _ = x ^ (1 / a) := by
        rw [div_eq_mul_one_div, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num)
          (by norm_num) (by linarith)]

private theorem ltpar_nine_pow_floor {x a : ℝ} (hx : 1 ≤ x) (ha : 0 < a) :
    (9 : ℝ) ^ ⌊logb 3 x / a⌋₊ ≤ x ^ (2 / a) := by
  have := pow_le_pow_left₀ (by positivity) (ltpar_three_pow_floor hx ha) 2
  rw [← pow_mul, mul_comm, pow_mul, show ((3 : ℝ) ^ 2) = 9 by norm_num] at this
  refine this.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  norm_num
  ring_nf

section K

variable {γ : ℝ}

/-- `k ≤ γ^{-1/16}`. -/
theorem ltpar_k_le (hγ : 0 < γ) : (ltpar_k γ : ℝ) ≤ γ ^ (-(1 / 16 : ℝ)) :=
  Nat.floor_le (Real.rpow_nonneg hγ.le _)

/-- `1 ≤ γ^{-a}` for `0 < γ ≤ 1`, `a ≥ 0`. -/
theorem ltpar_one_le_rpow_neg (hγ : 0 < γ) (hγ1 : γ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ γ ^ (-a) := by
  rw [Real.rpow_neg hγ.le]
  exact (one_le_inv₀ (Real.rpow_pos_of_pos hγ _)).2 (Real.rpow_le_one hγ.le hγ1 ha)

/-- `1 ≤ k`. -/
theorem ltpar_one_le_k (hγ : 0 < γ) (hγ1 : γ ≤ 1) : 1 ≤ ltpar_k γ :=
  (Nat.floor_pos).2 (ltpar_one_le_rpow_neg hγ hγ1 (by norm_num))

/-- `k ≥ ½ γ^{-1/16}`. -/
theorem ltpar_half_le_k (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    γ ^ (-(1 / 16 : ℝ)) / 2 ≤ ltpar_k γ := by
  have h1 : (1 : ℝ) ≤ ltpar_k γ := by exact_mod_cast ltpar_one_le_k hγ hγ1
  have := Nat.lt_floor_add_one (γ ^ (-(1 / 16 : ℝ)))
  unfold ltpar_k at h1 ⊢
  linarith

/-- `k² ≤ γ^{-1/8}`. -/
theorem ltpar_k_sq_le (hγ : 0 < γ) : (ltpar_k γ : ℝ) ^ 2 ≤ γ ^ (-(1 / 8 : ℝ)) := by
  calc (ltpar_k γ : ℝ) ^ 2 ≤ (γ ^ (-(1 / 16 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (ltpar_k_le hγ) 2
    _ = γ ^ (-(1 / 8 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le]; norm_num

/-- `9^{n-n₁} ≤ k^{2/15}`. -/
theorem ltpar_nine_pow_dn1_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (9 : ℝ) ^ ltpar_dn1 γ ≤ (ltpar_k γ : ℝ) ^ (2 / 15 : ℝ) := by
  have := ltpar_nine_pow_floor (x := (ltpar_k γ : ℝ)) (a := 15)
    (by exact_mod_cast ltpar_one_le_k hγ hγ1) (by norm_num)
  exact this

/-- `3^{n-n₁} ≤ γ^{-1/240}`. -/
theorem ltpar_three_pow_dn1_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (3 : ℝ) ^ ltpar_dn1 γ ≤ γ ^ (-(1 / 240 : ℝ)) := by
  have := ltpar_three_pow_floor (x := (ltpar_k γ : ℝ)) (a := 15)
    (by exact_mod_cast ltpar_one_le_k hγ hγ1) (by norm_num)
  refine this.trans ?_
  calc (ltpar_k γ : ℝ) ^ (1 / 15 : ℝ) ≤ (γ ^ (-(1 / 16 : ℝ))) ^ (1 / 15 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (ltpar_k_le hγ) (by norm_num)
    _ = γ ^ (-(1 / 240 : ℝ)) := by rw [← Real.rpow_mul hγ.le]; norm_num

/-- `K ≤ ⌈|log₃ γ|/24⌉`. -/
theorem ltpar_K_le_ceil (r : ℤ) : ltpar_K γ r ≤ ⌈|logb 3 γ| / 24⌉ := min_le_left _ _

/-- `n + K + 1 ≤ m - 3` for `m - n = r ≥ 0`. -/
theorem ltpar_K_add_one_le {r : ℤ} (hr : 0 ≤ r) : ltpar_K γ r + 1 ≤ r - 3 := by
  have := min_le_right ⌈|logb 3 γ| / 24⌉ (r / 2 - 4)
  unfold ltpar_K
  omega

/-- `K ≥ K₀` once `⌈|log₃ γ|/24⌉ ≥ K₀` and `m - n ≥ 2K₀ + 8`. -/
theorem ltpar_K_ge {K₀ : ℤ} {r : ℤ} (h1 : K₀ ≤ ⌈|logb 3 γ| / 24⌉) (h2 : 2 * K₀ + 8 ≤ r) :
    K₀ ≤ ltpar_K γ r := le_min h1 (by omega)

/-- `3^K ≤ 3 γ^{-1/24}`. -/
theorem ltpar_three_zpow_K_le (hγ : 0 < γ) (hγ1 : γ < 1) (r : ℤ) :
    (3 : ℝ) ^ (ltpar_K γ r) ≤ 3 * γ ^ (-(1 / 24 : ℝ)) := by
  have h1 : (ltpar_K γ r : ℝ) ≤ |logb 3 γ| / 24 + 1 := by
    have := Int.ceil_lt_add_one (|logb 3 γ| / 24)
    have h2 : (ltpar_K γ r : ℝ) ≤ ⌈|logb 3 γ| / 24⌉ := by exact_mod_cast ltpar_K_le_ceil r
    linarith
  have hlog : |logb 3 γ| = -logb 3 γ := abs_of_neg (Real.logb_neg (by norm_num) hγ hγ1)
  rw [← Real.rpow_intCast]
  calc (3 : ℝ) ^ ((ltpar_K γ r : ℤ) : ℝ) ≤ (3 : ℝ) ^ (|logb 3 γ| / 24 + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = 3 * γ ^ (-(1 / 24 : ℝ)) := by
        rw [Real.rpow_add (by norm_num), hlog, Real.rpow_one, mul_comm,
          show -logb 3 γ / 24 = logb 3 γ * (-(1 / 24)) by ring,
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hγ]

/-- `9^{K+1} ≤ 81 γ^{-1/12}`. -/
theorem ltpar_nine_zpow_K_le (hγ : 0 < γ) (hγ1 : γ < 1) (r : ℤ) :
    (9 : ℝ) ^ (ltpar_K γ r + 1) ≤ 81 * γ ^ (-(1 / 12 : ℝ)) := by
  have h := pow_le_pow_left₀ (zpow_nonneg (by norm_num) _) (ltpar_three_zpow_K_le hγ hγ1 r) 2
  have e9 : (9 : ℝ) ^ (ltpar_K γ r) = ((3 : ℝ) ^ (ltpar_K γ r)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  have e : (9 : ℝ) ^ (ltpar_K γ r + 1) = 9 * ((3 : ℝ) ^ (ltpar_K γ r)) ^ 2 := by
    rw [zpow_add₀ (by norm_num), zpow_one, e9, mul_comm]
  rw [e]
  have e2 : (3 * γ ^ (-(1 / 24 : ℝ))) ^ 2 = 9 * γ ^ (-(1 / 12 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (γ ^ _) 2, ← Real.rpow_mul hγ.le]; norm_num
  nlinarith [e2]

end K

section N

variable {γ : ℝ} {K : ℤ}

/-- `N ≤ γ^{-1/500}`. -/
theorem ltpar_N_le_rpow (hγ : 0 < γ) : (ltpar_N γ K : ℝ) ≤ γ ^ (-(1 / 500 : ℝ)) :=
  (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (Real.rpow_nonneg hγ.le _))

/-- `N ≤ 3^{K/2}`. -/
theorem ltpar_N_le_three_pow (K : ℤ) : (ltpar_N γ K : ℝ) ≤ (3 : ℝ) ^ ((K : ℝ) / 2) :=
  (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (by positivity))

/-- `1 ≤ N` for `γ ≤ 1` and `K ≥ 0`. -/
theorem ltpar_one_le_N (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hK : 0 ≤ K) : 1 ≤ ltpar_N γ K := by
  refine le_min ((Nat.floor_pos).2 (ltpar_one_le_rpow_neg hγ hγ1 (by norm_num)))
    ((Nat.floor_pos).2 (Real.one_le_rpow (by norm_num) (by positivity)))

/-- `9^{n-n₂} ≤ N^{1/2}`. -/
theorem ltpar_nine_pow_dn2_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hK : 0 ≤ K) :
    (9 : ℝ) ^ ltpar_dn2 γ K ≤ (ltpar_N γ K : ℝ) ^ (1 / 2 : ℝ) := by
  have := ltpar_nine_pow_floor (x := (ltpar_N γ K : ℝ)) (a := 4)
    (by exact_mod_cast ltpar_one_le_N hγ hγ1 hK) (by norm_num)
  rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num] at this
  exact this

/-- `3^{n-n₂} ≤ N^{1/4} ≤ γ^{-1/2000}`. -/
theorem ltpar_three_pow_dn2_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hK : 0 ≤ K) :
    (3 : ℝ) ^ ltpar_dn2 γ K ≤ γ ^ (-(1 / 2000 : ℝ)) := by
  have := ltpar_three_pow_floor (x := (ltpar_N γ K : ℝ)) (a := 4)
    (by exact_mod_cast ltpar_one_le_N hγ hγ1 hK) (by norm_num)
  refine this.trans ?_
  calc (ltpar_N γ K : ℝ) ^ (1 / 4 : ℝ) ≤ (γ ^ (-(1 / 500 : ℝ))) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (ltpar_N_le_rpow hγ) (by norm_num)
    _ = γ ^ (-(1 / 2000 : ℝ)) := by rw [← Real.rpow_mul hγ.le]; norm_num

end N

end LagrangianIntermittency.Invariance
