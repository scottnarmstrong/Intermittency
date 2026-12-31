module

public import AnomalousScaling.Frozen.Defs.blockLength
import IntermittentField.Propagation.Law.BlockLen
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Errors at slowly growing height (Proposition 10.11)

Source: `sections/10b-heights.tex:127-131`, `e.ty.clt.small`. If `γ → 0`, `H → ∞` and
`H = o(log h)`, then `e^{K H} (h^{-1} (1 + H) + (γ h)^{1/2} + 3^{-d h / 2} + γ^{1/8}) → 0` for all
`K`, and `N - 2 = H / (γ log 3)` is eventually at least `j h` for each `j`. -/

public section

open AnomalousScaling IntermittentField Filter Topology

namespace ScalarMultifractal.Typical.Fluctuations

variable {κ : ℝ} {γ H : ℕ → ℝ}

/-- `γ h^9` tends to zero. -/
private theorem tendsto_mul_pow (hκ : 2 / 3 < κ ∧ κ < 1) (hγ : ∀ n, 0 < γ n)
    (hγ0 : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun n ↦ γ n * (blockLength κ (γ n) : ℝ) ^ 9) atTop (𝓝 0) := by
  have hh := pglaw_blockLength_atTop (by linarith [hκ.1] : 0 < κ) hγ hγ0
  have h1 : Tendsto (fun n ↦
    3 * ((blockLength κ (γ n) : ℝ) ^ 9 * Real.exp (-(blockLength κ (γ n) : ℝ)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 9).comp hh).const_mul 3
  refine squeeze_zero'
    (by filter_upwards [hh.eventually_ge_atTop 1] with n hn; have := hγ n; positivity) ?_ h1
  filter_upwards [hγ0.eventually_le_const one_pos, hh.eventually_ge_atTop 1] with n hn hn1
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h2 : (blockLength κ (γ n) : ℝ) - 1 ≤ κ * |Real.logb 3 (γ n)| := by
    unfold blockLength
    linarith [Int.ceil_lt_add_one (κ * |Real.logb 3 (γ n)|)]
  have hl : Real.log (γ n) ≤ 0 := Real.log_nonpos (hγ n).le hn
  have h3 : κ * |Real.logb 3 (γ n)| ≤ -Real.log (γ n) := by
    rw [Real.logb, abs_div, abs_of_nonpos hl, abs_of_pos (by linarith)]
    calc _ ≤ 1 * (-Real.log (γ n) / Real.log 3) :=
          mul_le_mul_of_nonneg_right hκ.2.le (div_nonneg (by linarith) (by linarith))
      _ ≤ _ := by rw [one_mul]; exact div_le_self (by linarith) hl3
  have h4 : γ n ≤ 3 * Real.exp (-(blockLength κ (γ n) : ℝ)) := by
    calc γ n = Real.exp (Real.log (γ n)) := (Real.exp_log (hγ n)).symm
      _ ≤ Real.exp (1 + -(blockLength κ (γ n) : ℝ)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 * Real.exp (-(blockLength κ (γ n) : ℝ)) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (blockLength κ (γ n) : ℝ) ^ 9 by positivity)
  linarith

/-- **The errors tend to zero.** -/
theorem tendsto_error {d : ℕ} (hd : 2 ≤ d) (hκ : 2 / 3 < κ ∧ κ < 1) (hγ : ∀ n, 0 < γ n)
    (hγ0 : Tendsto γ atTop (𝓝 0))
    (hH : Tendsto H atTop atTop)
    (hlog : Tendsto (fun n ↦ H n / Real.log (blockLength κ (γ n))) atTop (𝓝 0)) {K : ℝ}
    (hK : 0 < K) :
    Tendsto (fun n ↦ K * Real.exp (K * H n) *
      (((1 + H n) / (blockLength κ (γ n) : ℝ) + (γ n * (blockLength κ (γ n) : ℝ)) ^ (1 / 2 : ℝ) +
      (3 : ℝ) ^ (-(d * (blockLength κ (γ n) : ℝ)) / 2)) + γ n ^ (1 / 8 : ℝ)) + K *
        Real.exp (-(2 * H n))) atTop (𝓝 0) := by
  have hh := pglaw_blockLength_atTop (by linarith [hκ.1] : 0 < κ) hγ hγ0
  have h1 : Tendsto (fun n ↦ 4 * K * (blockLength κ (γ n) : ℝ) ^ (-(1 / 2 : ℝ)) + K *
    Real.exp (-H n)) atTop (𝓝 0) := by
    have h2 := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hh).const_mul
      (4 * K)
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hH).const_mul K
    simpa using h2.add h3
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hH.eventually_ge_atTop 0, hh.eventually_ge_atTop 1] with n hn hn1
    have := hγ n
    positivity
  filter_upwards [hH.eventually_ge_atTop 0, hh.eventually_ge_atTop 3,
    (tendsto_mul_pow hκ hγ hγ0).eventually_le_const one_pos,
    hlog.eventually_le_const (show 0 < 1 / (2 * (K + 1)) by positivity)] with n hn hh3 h9 hl
  have hg := hγ n
  set h : ℝ := (blockLength κ (γ n) : ℝ)
  have hh0 : 0 < h := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hlh : 0 < Real.log h := Real.log_pos (by linarith)
  have hpow (k : ℕ) (hk : k ≤ 9) : γ n * h ^ k ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh1 hk) hg.le).trans h9
  have e1 : (γ n * h) ^ (1 / 2 : ℝ) ≤ h⁻¹ := by
    rw [← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [inv_pow, le_inv_comm₀ (by positivity) (by positivity), ← one_div,
      le_div_iff₀ (by positivity)]
    calc _ = γ n * h ^ 3 := by ring
      _ ≤ 1 := hpow 3 (by norm_num)
  have e2 : γ n ^ (1 / 8 : ℝ) ≤ h⁻¹ := by
    calc _ ≤ ((h⁻¹) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
          refine Real.rpow_le_rpow hg.le ?_ (by norm_num)
          rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
          exact hpow 8 (by norm_num)
      _ = h⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  have e3 : (3 : ℝ) ^ (-(d * h) / 2) ≤ h⁻¹ := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    calc _ ≤ (3 : ℝ) ^ (-h) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      _ = ((3 : ℝ) ^ h)⁻¹ := Real.rpow_neg (by norm_num) _
      _ ≤ h⁻¹ := by
          refine inv_anti₀ hh0 ?_
          have h3 : 1 ≤ Real.log 3 := by
            rw [Real.le_log_iff_exp_le (by norm_num)]
            linarith [Real.exp_one_lt_d9]
          rw [Real.rpow_def_of_pos (by norm_num)]
          have h4 := Real.add_one_le_exp (Real.log 3 * h)
          have h5 : h ≤ Real.log 3 * h := le_mul_of_one_le_left hh0.le h3
          linarith
  have e4 : Real.exp (K * H n) * (1 + H n) ≤ h ^ (1 / 2 : ℝ) := by
    have h2 : (K + 1) * H n ≤ 1 / 2 * Real.log h := by
      rw [div_le_iff₀ hlh, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hl
      linarith
    calc _ ≤ Real.exp (K * H n) * Real.exp (H n) :=
           mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (H n)]) (Real.exp_pos _).le
      _ = Real.exp ((K + 1) * H n) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (1 / 2 * Real.log h) := Real.exp_le_exp.2 h2
      _ = _ := by rw [Real.rpow_def_of_pos hh0, mul_comm]
  have e5 : ((1 + H n) / h + (γ n * h) ^ (1 / 2 : ℝ) + (3 : ℝ) ^ (-(d * h) / 2)) +
    γ n ^ (1 / 8 : ℝ) ≤ 4 * (1 + H n) * h⁻¹ := by
    have : 0 ≤ H n * h⁻¹ := by positivity
    rw [div_eq_mul_inv]
    linarith
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hK.le)
  calc _ ≤ K * Real.exp (K * H n) * (4 * (1 + H n) * h⁻¹) :=
         mul_le_mul_of_nonneg_left e5 (by positivity)
    _ = 4 * K * (Real.exp (K * H n) * (1 + H n) * h⁻¹) := by ring
    _ ≤ 4 * K * (h ^ (1 / 2 : ℝ) * h⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e4 (by positivity)) (by positivity)
    _ = _ := by
        congr 1
        rw [← Real.rpow_neg_one, ← Real.rpow_add hh0]
        norm_num

/-- The height is eventually so large that `N ≥ 2 + j h`. -/
theorem eventually_le_scales {N : ℕ → ℕ} (hκ : 2 / 3 < κ ∧ κ < 1) (hγ : ∀ n, 0 < γ n)
    (hγ0 : Tendsto γ atTop (𝓝 0))
    (hH : Tendsto (fun n ↦ ((N n : ℝ) - 2) * γ n * Real.log 3) atTop atTop) (j : ℕ) :
    ∀ᶠ n in atTop, 2 + j * blockLength κ (γ n) ≤ (N n : ℤ) := by
  have h1 : Tendsto (fun n ↦ j * Real.log 3 * (γ n * (blockLength κ (γ n) : ℝ))) atTop (𝓝 0) := by
    simpa using (pglaw_blockLength_mul hκ.1 hγ hγ0).const_mul (j * Real.log 3)
  filter_upwards [hH.eventually_ge_atTop 1, h1.eventually_le_const one_pos] with n h2 h3
  have hg : 0 < γ n * Real.log 3 := mul_pos (hγ n) (Real.log_pos (by norm_num))
  have h4 : (j * (blockLength κ (γ n) : ℝ)) * (γ n * Real.log 3) ≤ ((N n : ℝ) - 2) *
    (γ n * Real.log 3) := by linarith
  have h5 := le_of_mul_le_mul_right h4 hg
  have h6 : (2 : ℝ) + j * (blockLength κ (γ n) : ℝ) ≤ N n := by linarith
  exact_mod_cast h6

end ScalarMultifractal.Typical.Fluctuations
