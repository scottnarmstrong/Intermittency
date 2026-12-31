module

import IntermittentField.Exponents.Second.Upper
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Second order, Pass 2: real arithmetic for the cell bounds (08:257-266)

The constants `(a·3^g·(C(1+t)^6)^k)^q` with `1 + t ≤ Λ(N+3)` are at most `(a C^k Λ^{6k})^q (N+3)^{6kq} 3^{gq}`,
and the exponential errors `e^{-t}` with `t = τN + L` are dominated by `e^{-L}`.
-/

public section

namespace IntermittentField

/-- A cell constant `a 3^g (C u^6)^k` with `u ≤ Λ n`, raised to the power `q`. -/
theorem extwo_K_le {a C u Λ n g q : ℝ} {k : ℕ} (ha : 0 < a) (hC : 0 < C) (hu : 0 ≤ u) (hun : u ≤ Λ * n)
    (hn : 0 < n) (hq : 0 ≤ q) :
    (a * (3 : ℝ) ^ g * (C * u ^ 6) ^ k) ^ q ≤ (a * C ^ k * Λ ^ (6 * k)) ^ q * n ^ (6 * k * q) * (3 : ℝ) ^ (g * q) := by
  have hΛ : 0 ≤ Λ := (mul_nonneg_iff_of_pos_right hn).1 (hu.trans hun)
  have h1 : a * (3 : ℝ) ^ g * (C * u ^ 6) ^ k ≤ (a * C ^ k * Λ ^ (6 * k)) * (n ^ (6 * k)) * (3 : ℝ) ^ g := by
    have : (C * u ^ 6) ^ k = C ^ k * (u ^ k) ^ 6 := by ring
    have h2 : u ^ k ≤ (Λ * n) ^ k := pow_le_pow_left₀ hu hun k
    have h3 : (u ^ k) ^ 6 ≤ ((Λ * n) ^ k) ^ 6 := pow_le_pow_left₀ (by positivity) h2 6
    calc a * (3 : ℝ) ^ g * (C * u ^ 6) ^ k = a * C ^ k * (u ^ k) ^ 6 * (3 : ℝ) ^ g := by rw [this]; ring
      _ ≤ a * C ^ k * ((Λ * n) ^ k) ^ 6 * (3 : ℝ) ^ g := by gcongr
      _ = _ := by ring
  have h4 : 0 ≤ a * (3 : ℝ) ^ g * (C * u ^ 6) ^ k := by positivity
  refine (Real.rpow_le_rpow h4 h1 hq).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast n (6 * k), ← Real.rpow_mul hn.le, ← Real.rpow_mul (by norm_num)]
  push_cast
  ring_nf

/-- `3^N ≤ e^{2N}` to the power `2q`: the viscosity-free face constant at depth `N`. -/
theorem extwo_face_le {Cf q : ℝ} {N : ℤ} (hCf : 0 < Cf) (hN : 0 ≤ N) (hq : 0 ≤ q) :
    (Cf * (3 : ℝ) ^ N) ^ (2 * q) ≤ Cf ^ (2 * q) * Real.exp (4 * q * N) := by
  rw [Real.mul_rpow hCf.le (zpow_nonneg (by norm_num) _)]
  gcongr
  calc ((3 : ℝ) ^ N) ^ (2 * q) ≤ (Real.exp (2 * N)) ^ (2 * q) :=
        Real.rpow_le_rpow (zpow_nonneg (by norm_num) _) (extwo_three_zpow_le N hN) (by linarith)
    _ = Real.exp (4 * q * N) := by rw [← Real.exp_mul]; ring_nf

/-- `((3^{-N})^d)⁻¹ ^ q ≤ e^{2dqN}`. -/
theorem extwo_vol_le {q : ℝ} {N : ℤ} (d : ℕ) (hN : 0 ≤ N) (hq : 0 ≤ q) :
    ((((3 : ℝ) ^ (-N)) ^ d)⁻¹) ^ q ≤ Real.exp (2 * d * q * N) := by
  have h : ((((3 : ℝ) ^ (-N)) ^ d)⁻¹) = ((3 : ℝ) ^ N) ^ d := by
    rw [zpow_neg, inv_pow, inv_inv]
  rw [h]
  calc (((3 : ℝ) ^ N) ^ d) ^ q ≤ (Real.exp (2 * N) ^ d) ^ q :=
        Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (zpow_nonneg (by norm_num) _)
          (extwo_three_zpow_le N hN) d) hq
    _ = Real.exp (2 * d * q * N) := by
        rw [← Real.exp_nat_mul, ← Real.exp_mul]; ring_nf

/-- `e^{-2qN} ≤ 3^{-γ q N}` for `γ ≤ 1`. -/
theorem extwo_exp_le_three {γ q : ℝ} {N : ℤ} (hγ : γ ≤ 1) (hq : 0 ≤ q) (hN : 0 ≤ N) :
    Real.exp (-(2 * q * N)) ≤ (3 : ℝ) ^ (-(γ * q * N)) := by
  have h3 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    linarith
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine Real.exp_le_exp.2 ?_
  have hN' : (0 : ℝ) ≤ N := by exact_mod_cast hN
  have : γ * q * N * Real.log 3 ≤ 2 * q * N := by
    have h0 : 0 ≤ q * N := mul_nonneg hq hN'
    nlinarith [Real.log_pos (show (1 : ℝ) < 3 by norm_num), mul_le_mul_of_nonneg_left hγ h0]
  linarith

end IntermittentField
