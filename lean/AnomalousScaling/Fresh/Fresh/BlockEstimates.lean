module

public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.Defs.growthExponent
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Step.Tau.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scalar block estimates for the fresh field

These inequalities turn the clock and Taylor errors into `Cγ` and
`Cp²γ`, respectively, in the range of Theorem 3.7.
-/

public section

namespace AnomalousScaling.Fresh

/-- The sub-Gaussian scale imposed by the admissible range and the choice of `c₀`. -/
theorem fresh_smallness {p γ c c₀ b : ℝ} {g h J₀ : ℕ}
    (hγ : 0 < γ) (hp : 2 ≤ p) (hb : 1 ≤ b) (hc : 0 < c) (hc₀ : c ≤ c₀)
    (hcap : c₀ ≤ (b * Real.sqrt ((J₀ : ℝ) + 1))⁻¹)
    (hg : g ≤ J₀ * h) (hrange : p ^ 2 * γ * h ≤ c ^ 2) :
    p ^ 2 * (g * (b * Real.sqrt γ) ^ 2) ≤ 1 ∧ γ * g ≤ 1 / 4 := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hJ : 0 ≤ (J₀ : ℝ) := Nat.cast_nonneg _
  have hR : 0 < b * Real.sqrt ((J₀ : ℝ) + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_right (hc₀.trans hcap) hR.le
  rw [inv_mul_cancel₀ hR.ne'] at hmul
  have hsquare := pow_le_pow_left₀ (mul_nonneg hc.le hR.le) hmul 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), one_pow] at hsquare
  have hgle : (g : ℝ) ≤ (J₀ : ℝ) * h := by exact_mod_cast hg
  have hstep : p ^ 2 * γ * g ≤ c ^ 2 * J₀ :=
    (mul_le_mul_of_nonneg_left hgle (by positivity)).trans
      ((show p ^ 2 * γ * ((J₀ : ℝ) * h) = (p ^ 2 * γ * h) * J₀ by ring).le.trans
        (mul_le_mul_of_nonneg_right hrange hJ))
  have hmain : p ^ 2 * (g * (b * Real.sqrt γ) ^ 2) ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hγ.le]
    have h := mul_le_mul_of_nonneg_left hstep (sq_nonneg b)
    have h' := mul_nonneg (sq_nonneg c) (sq_nonneg b)
    linarith only [h, hsquare, h', show b ^ 2 * (p ^ 2 * γ * (g : ℝ)) = p ^ 2 * (g * (b ^ 2 * γ)) by ring]
  refine ⟨hmain, ?_⟩
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have hp2 : 4 ≤ p ^ 2 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp 2
  rw [mul_pow, Real.sq_sqrt hγ.le] at hmain
  have hbig := mul_le_mul hp2 hb2 zero_le_one (sq_nonneg p)
  have := mul_le_mul_of_nonneg_right hbig (show 0 ≤ γ * (g : ℝ) by positivity)
  linarith only [this, hmain, show p ^ 2 * b ^ 2 * (γ * (g : ℝ)) = p ^ 2 * (g * (b ^ 2 * γ)) by ring]

/-- The `σ̄` error and the quadratic clock error are (O(γ)) after summation. -/
theorem fresh_clock_range {γ K : ℝ} {g h J₀ : ℕ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hK : 0 ≤ K) (hh : 1 ≤ h) (hg : g ≤ J₀ * h) (hlog : |Real.log γ| ≤ 2 * h)
    (hsmall : Real.sqrt γ * (h : ℝ) ^ 2 ≤ 1)
    (hsmallK : Real.sqrt γ * (h : ℝ) ^ 2 ≤ (2 * K)⁻¹) :
    let r := K * Real.sqrt γ * |Real.log γ|
    r ≤ 1 ∧ 20 * (γ * g) * (r + γ * g) ≤
      (20 * (2 * K * J₀ + (J₀ : ℝ) ^ 2)) * γ := by
  let r := K * Real.sqrt γ * |Real.log γ|
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hgle : (g : ℝ) ≤ (J₀ : ℝ) * h := by exact_mod_cast hg
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hrh : r * h ≤ (2 * K) * (Real.sqrt γ * (h : ℝ) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ K * Real.sqrt γ * (h : ℝ) by positivity)
    dsimp [r]
    linarith only [this, show K * Real.sqrt γ * (h : ℝ) * |Real.log γ| =
      K * Real.sqrt γ * |Real.log γ| * h by ring,
      show K * Real.sqrt γ * (h : ℝ) * (2 * h) = (2 * K) * (Real.sqrt γ * (h : ℝ) ^ 2) by ring]
  have hrh' : r * h ≤ 2 * K := hrh.trans ((mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq (mul_one _))
  have hrr : r ≤ 1 := by
    by_cases hK0 : K = 0
    · simp [r, hK0]
    · refine (le_mul_of_one_le_right hr0 hh1).trans (hrh.trans ?_)
      exact (mul_le_mul_of_nonneg_left hsmallK (by positivity)).trans_eq
        (mul_inv_cancel₀ (mul_ne_zero two_ne_zero hK0))
  have hrg : r * g ≤ 2 * K * J₀ := by
    exact (mul_le_mul_of_nonneg_left hgle hr0).trans
      ((show r * ((J₀ : ℝ) * h) = (r * h) * J₀ by ring).le.trans
        (mul_le_mul_of_nonneg_right hrh' (Nat.cast_nonneg _)))
  have hh₂ : γ * (h : ℝ) ^ 2 ≤ 1 := by
    have hsqrt : Real.sqrt γ ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hγ1
    have h := mul_le_mul hsqrt hsmall (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) zero_le_one
    rw [one_mul, ← mul_assoc, ← sq, Real.sq_sqrt hγ.le] at h
    exact h
  have hgg : γ * (g : ℝ) ^ 2 ≤ (J₀ : ℝ) ^ 2 := by
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg g) hgle 2) hγ.le
    rw [mul_pow, mul_left_comm γ] at hs
    exact hs.trans ((mul_le_mul_of_nonneg_left hh₂ (sq_nonneg _)).trans_eq (mul_one _))
  refine ⟨hrr, ?_⟩
  have := mul_le_mul_of_nonneg_left (add_le_add hrg hgg) (show 0 ≤ 20 * γ by positivity)
  linarith only [this, show 20 * γ * (r * (g : ℝ) + γ * (g : ℝ) ^ 2) =
    20 * (γ * g) * (r + γ * g) by ring,
    show 20 * γ * (2 * K * (J₀ : ℝ) + (J₀ : ℝ) ^ 2) =
      20 * (2 * K * J₀ + (J₀ : ℝ) ^ 2) * γ by ring]

/-- The two Taylor error terms after substituting the shell bound `b√γ`. -/
theorem fresh_taylor_range {p γ b : ℝ} {g h J₀ : ℕ} (hγ : 0 < γ) (hb : 0 ≤ b)
    (hg₁ : 1 ≤ g) (hg : g ≤ J₀ * h) (hsmall : Real.sqrt γ * (h : ℝ) ^ 2 ≤ 1)
    (hψ : p ^ 2 * (g * (b * Real.sqrt γ) ^ 2) ≤ 1) :
    p ^ 2 * Real.sqrt (g * (b * Real.sqrt γ) ^ 2) ^ 3 +
      p ^ 4 * (g * (b * Real.sqrt γ) ^ 4) ≤
        (b ^ 3 * (J₀ : ℝ) ^ 2 + b ^ 2) * (p ^ 2 * γ) := by
  let ε := b * Real.sqrt γ
  have hε : 0 ≤ ε := mul_nonneg hb (Real.sqrt_nonneg _)
  have hε₂ : ε ^ 2 = b ^ 2 * γ := by dsimp [ε]; rw [mul_pow, Real.sq_sqrt hγ.le]
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg₁
  have hgle : (g : ℝ) ≤ (J₀ : ℝ) * h := by exact_mod_cast hg
  have hroot : Real.sqrt (g * ε ^ 2) ≤ ε * g := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.2 (Or.inr hg1)) hε
  have hcube : Real.sqrt (g * ε ^ 2) ^ 3 ≤ b ^ 3 * (J₀ : ℝ) ^ 2 * γ := by
    rw [pow_succ, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (g * ε ^ 2) * (ε * g) := mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = ε ^ 3 * (g : ℝ) ^ 2 := by ring
      _ ≤ ε ^ 3 * (((J₀ : ℝ) * h) ^ 2) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hgle 2) (pow_nonneg hε _)
      _ = (b ^ 3 * (J₀ : ℝ) ^ 2 * γ) * (Real.sqrt γ * (h : ℝ) ^ 2) := by
        rw [show ε ^ 3 = (b ^ 2 * γ) * (b * Real.sqrt γ) by rw [pow_succ, hε₂]]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq (mul_one _)
  have hfour : p ^ 4 * (g * ε ^ 4) ≤ b ^ 2 * (p ^ 2 * γ) := by
    rw [show p ^ 4 * ((g : ℝ) * ε ^ 4) = (p ^ 2 * (g * ε ^ 2)) * (p ^ 2 * ε ^ 2) by ring,
      hε₂]
    have h : p ^ 2 * ((g : ℝ) * (b ^ 2 * γ)) ≤ 1 := by
      simpa only [mul_pow, Real.sq_sqrt hγ.le] using hψ
    exact (mul_le_mul_of_nonneg_right h (show 0 ≤ p ^ 2 * (b ^ 2 * γ) by positivity)).trans_eq (by ring)
  exact (add_le_add (mul_le_mul_of_nonneg_left hcube (sq_nonneg p)) hfour).trans_eq (by ring)

/-- The clock exponent in the fresh-field moment lies below one. -/
theorem fresh_growth_mul_tau_le_one {d : ℕ} (hd : 2 ≤ d) {ν γ cstar p : ℝ}
    (hγ : 0 < γ) (hcstar : 0 < cstar) (hp : 2 ≤ p) (l : ℤ) (g : ℕ)
    (hsmall : p ^ 2 * (γ * g) ≤ 1) :
    growthExponent d p * tau ν γ cstar l g ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hg := (Range.growth_exponent_bounds hp hd').2.1
  have hτ := Tau.tau_bounds (ν := ν) (ϱ := molecularRatio ν γ cstar) (τ := tau ν γ cstar)
    hcstar hγ (fun _ ↦ rfl) (fun _ _ ↦ rfl) l g
  have hτ0 : 0 ≤ tau ν γ cstar l g := by
    refine (div_nonneg (by positivity) ?_).trans hτ.1
    unfold molecularRatio
    positivity
  have hlog : Real.log 3 ≤ 4 := by linarith only [Real.log_three_lt_d9]
  have ht : tau ν γ cstar l g ≤ 4 * (γ * g) := hτ.2.trans
    ((show Real.log 3 * γ * (g : ℝ) = Real.log 3 * (γ * g) by ring).le.trans
      (mul_le_mul_of_nonneg_right hlog (by positivity)))
  calc
    _ ≤ (p ^ 2 / 4) * (4 * (γ * g)) := mul_le_mul hg ht hτ0 (by positivity)
    _ = p ^ 2 * (γ * g) := by ring
    _ ≤ 1 := hsmall

end AnomalousScaling.Fresh
