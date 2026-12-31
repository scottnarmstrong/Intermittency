module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The scales of the proof of Theorem 3.1 (`05-lower.tex:18`, Step 1)

For `k ≥ k₀`, `L = m' - k`, `s = ⌊k/8⌋`, `T = ⌊⌊k/4⌋/Δ⌋` and `l_t = L + tΔ`, `0 ≤ t ≤ T`, Step 1 asserts
`T ≥ k/(5Δ)`, `l_1 ≥ n + k_in + Δ` and `l_T + 2 + b ≤ m' - s` for `k₀ ≤ k ≤ m' - n - k_in`, with
`Δ ≥ b + 10`, `k₀ ≥ max{25Δ, 2b + 20}`; and, with `c₀ = log 3/(5Δ)`, `3^{-T} ≤ e^{-c₀ k}` and
`c₀ ≤ 1/4`. Also `T ≤ #I ≤ TΔ` for `I = [l_1 + 2, l_T + 2 + b]` (used for `ϑ = T/(20 #I) ≥ (20Δ)⁻¹`). -/

@[expose] public section

namespace QuenchedIntermittency

/-- `s = ⌊k/8⌋` (`05-lower.tex:18`). -/
def lowS (k : ℤ) : ℤ := k / 8

/-- `T = ⌊⌊k/4⌋/Δ⌋` (`05-lower.tex:18`). -/
def lowT (Δ : ℕ) (k : ℤ) : ℕ := (k / 4).toNat / Δ

/-- `l_t = L + tΔ` with `L = m' - k` (`05-lower.tex:18`). -/
def lowScale (m' k : ℤ) (Δ t : ℕ) : ℤ := m' - k + t * Δ

/-- `c₀ = log 3/(5Δ)` (`05-lower.tex:18`). -/
noncomputable def lowC0 (Δ : ℕ) : ℝ := Real.log 3 / (5 * Δ)

private theorem lowT_div_mod {Δ : ℕ} (hΔ : 0 < Δ) {k : ℤ} (hk : 0 ≤ k) :
    (Δ : ℤ) * lowT Δ k ≤ k / 4 ∧ k / 4 < (Δ : ℤ) * lowT Δ k + Δ := by
  have h1 := Nat.div_add_mod ((k / 4).toNat) Δ
  have h2 := Nat.mod_lt ((k / 4).toNat) hΔ
  have h3 : ((k / 4).toNat : ℤ) = k / 4 := Int.toNat_of_nonneg (by lia)
  unfold lowT
  generalize (k / 4).toNat / Δ = T at *
  generalize (k / 4).toNat % Δ = r at *
  lia

/-- `Δ T ≤ ⌊k/4⌋`. -/
theorem lowT_mul_le {Δ : ℕ} (hΔ : 0 < Δ) {k : ℤ} (hk : 0 ≤ k) :
    (Δ : ℤ) * lowT Δ k ≤ k / 4 := (lowT_div_mod hΔ hk).1

/-- `T ≥ k/(5Δ)` once `k ≥ 25Δ` and `Δ ≥ 4`. -/
theorem le_mul_lowT {Δ : ℕ} (hΔ : 4 ≤ Δ) {k : ℤ} (hk : 25 * (Δ : ℤ) ≤ k) :
    k ≤ 5 * Δ * lowT Δ k := by
  obtain ⟨-, h⟩ := lowT_div_mod (Δ := Δ) (by lia) (k := k) (by lia)
  rw [mul_assoc]
  generalize (Δ : ℤ) * lowT Δ k = X at h ⊢
  lia

/-- `l_1 ≥ n + k_in + Δ` for `k ≤ m' - n - k_in`. -/
theorem lowScale_one_ge {Δ : ℕ} {m' n kin k : ℤ} (hk : k ≤ m' - n - kin) :
    n + kin + Δ ≤ lowScale m' k Δ 1 := by
  unfold lowScale
  push_cast
  lia

/-- `l_T + 2 + b ≤ m' - s` for `k ≥ 2b + 20`. -/
theorem lowScale_top_le {Δ : ℕ} (hΔ : 0 < Δ) {m' k : ℤ} {b : ℕ} (hk : 2 * (b : ℤ) + 20 ≤ k) :
    lowScale m' k Δ (lowT Δ k) + 2 + b ≤ m' - lowS k := by
  have h := lowT_mul_le hΔ (k := k) (by lia)
  unfold lowScale lowS
  rw [show ((lowT Δ k : ℕ) : ℤ) * Δ = (Δ : ℤ) * lowT Δ k by ring]
  generalize (Δ : ℤ) * lowT Δ k = X at h ⊢
  lia

/-- `3^{-T} ≤ e^{-c₀ k}` for `k ≥ 25 Δ`, `Δ ≥ 4`. -/
theorem three_zpow_neg_lowT_le {Δ : ℕ} (hΔ : 4 ≤ Δ) {k : ℤ} (hk : 25 * (Δ : ℤ) ≤ k) :
    (3 : ℝ) ^ (-(lowT Δ k : ℤ)) ≤ Real.exp (-(lowC0 Δ * k)) := by
  have h1 : (k : ℝ) ≤ 5 * Δ * lowT Δ k := by exact_mod_cast le_mul_lowT hΔ hk
  have hΔ0 : (0 : ℝ) < 5 * Δ := by positivity
  have h2 : lowC0 Δ * k ≤ lowT Δ k * Real.log 3 := by
    unfold lowC0
    rw [div_mul_eq_mul_div, div_le_iff₀ hΔ0]
    nlinarith [Real.log_pos (show (1 : ℝ) < 3 by norm_num)]
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
  refine Real.exp_le_exp.2 ?_
  push_cast
  linarith only [h2]

/-- `c₀ > 0`. -/
theorem lowC0_pos {Δ : ℕ} (hΔ : 0 < Δ) : 0 < lowC0 Δ :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

/-- `c₀ ≤ 1/4` for `Δ ≥ 1`. -/
theorem lowC0_le_quarter {Δ : ℕ} (hΔ : 1 ≤ Δ) : lowC0 Δ ≤ 1 / 4 := by
  have h1 : Real.log 3 ≤ 5 / 4 := by
    refine (Real.log_le_iff_le_exp (by norm_num)).2 ?_
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.add_one_le_exp (1 / 4 : ℝ)
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.exp_add]
    nlinarith
  have h2 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  unfold lowC0
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.log_pos (show (1 : ℝ) < 3 by norm_num)]

/-- The choice of `Δ` in test (d) (`05-lower.tex:32`): `C_reg e^{2C_reg} e^{-2(j+1)} ≤ 1/1000` for
all `j ≥ J`; the test `X_{l_t+2}(x_t, α; ν) ≤ j_*`, `j_* = Δ - j_d - 2 ≥ J`, then fails with probability
at most `1/1000` by the tail `P[X ≥ j] ≤ C_reg e^{2C_reg} e^{-2j}` of `qienergy_small_cube` (Lemma 7.1). -/
theorem exists_depth_threshold {Creg : ℝ} (hC : 0 ≤ Creg) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      Creg * Real.exp (2 * Creg) * Real.exp (-(2 * ((j : ℝ) + 1))) ≤ 1 / 1000 := by
  set C := Creg * Real.exp (2 * Creg) with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨⌈1000 * C⌉₊ + 1, fun j hj ↦ ?_⟩
  have h1 : 1000 * C ≤ j := by
    have := Nat.le_ceil (1000 * C)
    have h : ((⌈1000 * C⌉₊ + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
    push_cast at h
    linarith only [this, h]
  have h2 : 2 * ((j : ℝ) + 1) + 1 ≤ Real.exp (2 * ((j : ℝ) + 1)) := Real.add_one_le_exp _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

end QuenchedIntermittency
