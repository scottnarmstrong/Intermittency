module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The depth `K'` and the powers of `γ`

`01-statements.tex:568-570`, `11-law.tex:24`. -/

public section

namespace LagrangianIntermittency.Affine

/-- For small `γ` and `m ≥ n + 32`, `K' = min{⌊|log₃γ|/(16(d+1))⌋, ⌊(m-n)/4⌋ - 4}` satisfies
`1 ≤ K'`, `4K' ≤ m - n - 16` and `3^{4K'} ≤ γ^{-1/(4(d+1))}`. -/
theorem affBind_depth {d : ℕ} {γ : ℝ} {m n : ℤ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hγd : γ ≤ (3 : ℝ) ^ (-(16 * ((d : ℝ) + 1)))) (hnm : n + 32 ≤ m) :
    let K : ℤ := min ⌊|Real.logb 3 γ| / (16 * (d + 1))⌋ (⌊((m - n : ℤ) : ℝ) / 4⌋ - 4)
    1 ≤ K ∧ 4 * K ≤ m - n - 16 ∧ (3 : ℝ) ^ (4 * K) ≤ γ ^ (-(1 / ((d : ℝ) + 1) / 4)) := by
  intro K
  have hKd : K ≤ ⌊|Real.logb 3 γ| / (16 * (d + 1))⌋ := min_le_left _ _
  have hKm : K ≤ ⌊((m - n : ℤ) : ℝ) / 4⌋ - 4 := min_le_right _ _
  have hL : |Real.logb 3 γ| = -Real.logb 3 γ :=
    abs_of_nonpos (Real.logb_nonpos (by norm_num) hγ.le hγ1)
  have hbig : 16 * ((d : ℝ) + 1) ≤ |Real.logb 3 γ| := by
    have h := (Real.logb_le_iff_le_rpow (by norm_num) hγ).2 hγd
    exact (le_neg_of_le_neg h).trans (neg_le_abs _)
  refine ⟨le_min (Int.le_floor.2 ?_) ?_, ?_, ?_⟩
  · rw [Int.cast_one, one_le_div (by positivity)]
    exact hbig
  · have : (8 : ℤ) ≤ ⌊((m - n : ℤ) : ℝ) / 4⌋ := Int.le_floor.2 (by
      have : (32 : ℝ) ≤ ((m - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (32 : ℤ) ≤ m - n)
      push_cast at this ⊢
      linarith)
    omega
  · have h1 : ((K + 4 : ℤ) : ℝ) ≤ ((m - n : ℤ) : ℝ) / 4 := Int.le_floor.1 (by omega)
    have h2 : ((4 * K + 16 : ℤ) : ℝ) ≤ ((m - n : ℤ) : ℝ) := by
      push_cast at h1 ⊢
      linarith
    have := Int.cast_le.1 h2
    omega
  · have h1 : (K : ℝ) ≤ |Real.logb 3 γ| / (16 * (d + 1)) := Int.le_floor.1 hKd
    have h2 : ((4 * K : ℤ) : ℝ) ≤ Real.logb 3 γ * (-(1 / ((d : ℝ) + 1) / 4)) := by
      have e : Real.logb 3 γ * (-(1 / ((d : ℝ) + 1) / 4)) =
          4 * (|Real.logb 3 γ| / (16 * (d + 1))) := by
        rw [hL]
        field_simp
        ring
      rw [e]
      push_cast
      linarith
    rw [← Real.rpow_intCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans_eq ?_
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hγ]

/-- The final powers of `γ` (`11-law.tex:24`): with `A = c e₁ (1+e₂)² n`, `e₁ = E √(4qγ)`,
`e₂ = E √(16qγ)`, `16qγ ≤ 1` and `t ≤ γ^{-θ/4}`, the bound of Step 3 is at most
`C (γ^{θ/4} + s)` with `C` independent of `γ`. -/
theorem affBind_powers {c E q γ n h θ t s : ℝ} (hc : 0 ≤ c) (hE : 0 ≤ E) (hq : 1 ≤ q)
    (hγ : 0 < γ) (h16 : 16 * q * γ ≤ 1) (hn : 0 ≤ n) (hh : 0 ≤ h) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hs : 0 ≤ s) (htγ : t ≤ γ ^ (-(θ / 4))) :
    let A := c * (E * Real.sqrt (4 * q * γ)) * (1 + E * Real.sqrt (16 * q * γ)) ^ 2 * n
    let A₀ := c * (E * Real.sqrt (4 * q)) * (1 + E) ^ 2 * n
    c * (t * (A ^ θ * (A + h * (n + A)) ^ (1 - θ)) + s * (n + A)) ≤
      c * (A₀ ^ θ * (A₀ + h * (n + A₀)) ^ (1 - θ) + n + A₀) * (γ ^ (θ / 4) + s) := by
  intro A A₀
  have hγ1 : γ ≤ 1 := by nlinarith only [h16, hq, hγ]
  have hA0 : 0 ≤ A := by positivity
  have hA00 : 0 ≤ A₀ := by positivity
  have hAle : A ≤ A₀ * Real.sqrt γ := by
    have h1 : Real.sqrt (16 * q * γ) ≤ 1 := Real.sqrt_le_one.2 h16
    have h2 : 1 + E * Real.sqrt (16 * q * γ) ≤ 1 + E := by
      have := mul_le_mul_of_nonneg_left h1 hE
      linarith
    have h3 : Real.sqrt (4 * q * γ) = Real.sqrt (4 * q) * Real.sqrt γ :=
      Real.sqrt_mul (by positivity) _
    calc A ≤ c * (E * Real.sqrt (4 * q * γ)) * (1 + E) ^ 2 * n := by
          simp only [A]
          gcongr
      _ = A₀ * Real.sqrt γ := by
          simp only [A₀, h3]
          ring
  have hAle' : A ≤ A₀ := hAle.trans (mul_le_of_le_one_right hA00 (Real.sqrt_le_one.2 hγ1))
  have hB0 : 0 ≤ A + h * (n + A) := add_nonneg hA0 (mul_nonneg hh (add_nonneg hn hA0))
  have hB00 : 0 ≤ A₀ + h * (n + A₀) := add_nonneg hA00 (mul_nonneg hh (add_nonneg hn hA00))
  set P : ℝ := A₀ ^ θ * (A₀ + h * (n + A₀)) ^ (1 - θ) with hP
  have hP0 : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hA00 _) (Real.rpow_nonneg hB00 _)
  have hfirst : t * (A ^ θ * (A + h * (n + A)) ^ (1 - θ)) ≤ P * γ ^ (θ / 4) := by
    have h1 : A ^ θ ≤ A₀ ^ θ * γ ^ (θ / 2) := by
      refine (Real.rpow_le_rpow hA0 hAle hθ).trans_eq ?_
      rw [Real.mul_rpow hA00 (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hγ.le,
        one_div_mul_eq_div]
    have h2 : (A + h * (n + A)) ^ (1 - θ) ≤ (A₀ + h * (n + A₀)) ^ (1 - θ) :=
      Real.rpow_le_rpow hB0
        (add_le_add hAle' (mul_le_mul_of_nonneg_left (add_le_add le_rfl hAle') hh)) (by linarith)
    have h3 : γ ^ (-(θ / 4)) * γ ^ (θ / 2) = γ ^ (θ / 4) := by
      rw [← Real.rpow_add hγ]
      congr 1
      ring
    calc _ ≤ γ ^ (-(θ / 4)) * ((A₀ ^ θ * γ ^ (θ / 2)) * (A₀ + h * (n + A₀)) ^ (1 - θ)) :=
          mul_le_mul htγ (mul_le_mul h1 h2 (Real.rpow_nonneg hB0 _)
            (mul_nonneg (Real.rpow_nonneg hA00 _) (Real.rpow_nonneg hγ.le _)))
            (mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _))
            (Real.rpow_nonneg hγ.le _)
      _ = P * γ ^ (θ / 4) := by rw [← h3, hP]; ring
  have hsecond : s * (n + A) ≤ (n + A₀) * s := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hAle') hs
  have hγθ : 0 ≤ γ ^ (θ / 4) := Real.rpow_nonneg hγ.le _
  have hnA0 : 0 ≤ n + A₀ := add_nonneg hn hA00
  rw [mul_assoc c]
  refine mul_le_mul_of_nonneg_left ((add_le_add hfirst hsecond).trans ?_) hc
  nlinarith only [mul_nonneg hP0 hs, mul_nonneg hnA0 hγθ]

end LagrangianIntermittency.Affine
