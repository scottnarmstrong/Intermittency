module

public import LagrangianIntermittency.Invariance.Parameters.Bounds
import LagrangianIntermittency.Invariance.Parameters.Asymptotics

/-! # The parameters of §13: the limits `K → ∞`, `N → ∞`, `ϑ → 0`

`sections/10-clt.tex:100,114`: along `γ → 0+` and `m - n → ∞`, `K → ∞`, `N → ∞`, `ϑ → 0`. The filter
is `𝓝[>] 0 ×ˢ atTop` on `ℝ × ℕ`, the pair `(γ, m - n)`. -/

public section

namespace LagrangianIntermittency.Invariance

open Filter Topology Real

/-- `K(γ, r) → ∞` as `γ → 0+` and `r → ∞`. -/
theorem ltpar_tendsto_K : Tendsto (fun p : ℝ × ℕ ↦ ltpar_K p.1 p.2) (𝓝[>] (0 : ℝ) ×ˢ atTop) atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  have h1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, b ≤ ⌈|logb 3 γ| / 24⌉ := by
    filter_upwards [tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero (-(24 * b * Real.log 3))]
      with γ hγ
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h2 : (b : ℝ) ≤ |logb 3 γ| / 24 := by
      have h3 : logb 3 γ ≤ -(24 * b) := by
        rw [Real.logb, div_le_iff₀ hl3]; linarith
      have := neg_le_abs (logb 3 γ)
      linarith
    exact Int.cast_le.1 (h2.trans (Int.le_ceil _))
  have h2 : ∀ᶠ r : ℕ in atTop, b ≤ (r : ℤ) / 2 - 4 := by
    filter_upwards [eventually_ge_atTop (2 * b + 8).toNat] with r hr
    omega
  filter_upwards [tendsto_fst.eventually h1, tendsto_snd.eventually h2] with p hp1 hp2
  exact le_min hp1 hp2

/-- `N(γ, K(γ, r)) → ∞`. -/
theorem ltpar_tendsto_N :
    Tendsto (fun p : ℝ × ℕ ↦ ltpar_N p.1 (ltpar_K p.1 p.2)) (𝓝[>] (0 : ℝ) ×ˢ atTop) atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  have h1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, b ≤ ⌊γ ^ (-(1 / 500 : ℝ))⌋₊ :=
    (tendsto_nat_floor_atTop.comp (ltpar_tendsto_rpow_neg (by norm_num : (0 : ℝ) < 1 / 500))).eventually_ge_atTop b
  have h2 : ∀ᶠ K : ℤ in atTop, b ≤ ⌊(3 : ℝ) ^ ((K : ℝ) / 2)⌋₊ := by
    have : Tendsto (fun K : ℤ ↦ (3 : ℝ) ^ ((K : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
        ((tendsto_intCast_atTop_atTop).atTop_div_const (by norm_num))
    exact (tendsto_nat_floor_atTop.comp this).eventually_ge_atTop b
  filter_upwards [tendsto_fst.eventually h1, ltpar_tendsto_K.eventually h2] with p hp1 hp2
  exact le_min hp1 hp2

/-- `X = 9^{K-k₀} → ∞`. -/
theorem ltpar_tendsto_nine_zpow (k₀ : ℕ) :
    Tendsto (fun p : ℝ × ℕ ↦ (9 : ℝ) ^ (ltpar_K p.1 p.2 - k₀)) (𝓝[>] (0 : ℝ) ×ˢ atTop) atTop := by
  have h : Tendsto (fun K : ℤ ↦ (9 : ℝ) ^ (K - k₀)) atTop atTop := by
    have h1 : Tendsto (fun K : ℤ ↦ Real.log 9 * ((K : ℝ) - k₀)) atTop atTop :=
      Tendsto.const_mul_atTop (Real.log_pos (by norm_num))
        (tendsto_atTop_add_const_right _ _ tendsto_intCast_atTop_atTop)
    refine (Real.tendsto_exp_atTop.comp h1).congr fun K ↦ ?_
    simp only [Function.comp]
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
    push_cast; ring_nf
  exact h.comp ltpar_tendsto_K

/-- `ϑ → 0`, in the form `exp (-c X) → 0` for `X → ∞`, `c > 0`. -/
theorem ltpar_tendsto_theta {cex : ℝ} (hcex : 0 < cex) (k₀ : ℕ) :
    Tendsto (fun p : ℝ × ℕ ↦ ltpar_theta cex k₀ (ltpar_K p.1 p.2)) (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) := by
  have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((ltpar_tendsto_nine_zpow k₀).const_mul_atTop (by positivity : 0 < cex / 36)))
  refine this.congr fun p ↦ ?_
  simp only [Function.comp, ltpar_theta]
  congr 1; ring

end LagrangianIntermittency.Invariance
