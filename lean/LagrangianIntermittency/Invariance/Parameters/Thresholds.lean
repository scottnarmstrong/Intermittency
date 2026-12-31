module

public import LagrangianIntermittency.Invariance.Parameters.Bounds
import LagrangianIntermittency.Invariance.Parameters.Asymptotics

/-! # The parameters of §13: the thresholds `γ₂`, `K₀`, `N₂`

`sections/10-clt.tex:50-60`: (e.clt.thresholds) and the choice `γ₂`, `K₀`, `N₂ = 2K₀ + 8`.
The constants of the text are inputs: `C_abk` (the `C` of [ABK26, Prop. 5.2]), `C_t` (of `e.exit.threshold`),
`C_ex` (of `p.exit`), `C_ρ` (the constant making `ρ = C_ρ √γ |log γ| ≤ 1/3` in the comparison (1.2) of AZ), `s₊`,
and the threshold `γ₁` of `p.exit`. -/

public section

namespace LagrangianIntermittency.Invariance

open Filter Topology Real

/-- The threshold `γ₂ ≤ γ₁` and the integer `K₀ ≥ 1` of `10:57`, depending only on the input constants.
For `0 < γ ≤ γ₂`: `C_abk γ^{1/2}|log γ|^{7/2} ≤ γ^{1/3} ≤ 1/4`, `C_t γ|log γ|⁶ ≤ 1`,
`k^{2/15} ≥ max {2 s₊, 3 C_ex}`, `C_ρ √γ|log γ| ≤ 1/3`, `γ|log γ| ≤ 1/4`, `⌈|log₃ γ|/24⌉ ≥ K₀`; and for
every integer `K ≥ K₀`: `9^{K-k₀} ≥ 3 C_ex` and `N ≥ (6 C_ex s₊)²`. -/
theorem ltpar_exists_thresholds {γ₁ sp : ℝ} (hγ₁ : 0 < γ₁) (hsp : 0 < sp) (Cabk Ct Cex Cρ : ℝ) :
    ∃ (γ₂ : ℝ) (K₀ : ℕ), 0 < γ₂ ∧ γ₂ ≤ γ₁ ∧ γ₂ ≤ 1 / 4 ∧ 1 ≤ K₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₂ →
      (Cabk * √γ * |Real.log γ| ^ (7 / 2 : ℝ) ≤ γ ^ (1 / 3 : ℝ) ∧ γ ^ (1 / 3 : ℝ) ≤ 1 / 4) ∧
      Ct * γ * |Real.log γ| ^ 6 ≤ 1 ∧
      max (2 * sp) (3 * Cex) ≤ (ltpar_k γ : ℝ) ^ (2 / 15 : ℝ) ∧
      Cρ * √γ * |Real.log γ| ≤ 1 / 3 ∧ γ * |Real.log γ| ≤ 1 / 4 ∧
      (K₀ : ℤ) ≤ ⌈|logb 3 γ| / 24⌉ ∧
      ∀ K : ℤ, (K₀ : ℤ) ≤ K → 3 * Cex ≤ (9 : ℝ) ^ (K - ltpar_k0 sp : ℤ) ∧
        (6 * Cex * sp) ^ 2 ≤ ltpar_N γ K := by
  obtain ⟨j1, hj1⟩ := pow_unbounded_of_one_lt (3 * Cex) (by norm_num : (1 : ℝ) < 9)
  obtain ⟨j2, hj2⟩ := pow_unbounded_of_one_lt ((6 * Cex * sp) ^ 2) (by norm_num : (1 : ℝ) < 3)
  set K₀ : ℕ := max 1 (max (ltpar_k0 sp + j1) (2 * j2)) with hK₀
  have hK1 : ∀ K : ℤ, (K₀ : ℤ) ≤ K → 3 * Cex ≤ (9 : ℝ) ^ (K - ltpar_k0 sp : ℤ) ∧
      3 ^ j2 ≤ ⌊(3 : ℝ) ^ ((K : ℝ) / 2)⌋₊ := fun K hK ↦ by
    have h1 : (ltpar_k0 sp + j1 : ℤ) ≤ K := by
      have : ltpar_k0 sp + j1 ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
      omega
    have h2 : (2 * j2 : ℤ) ≤ K := by
      have : 2 * j2 ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
      omega
    refine ⟨hj1.le.trans ?_, Nat.le_floor ?_⟩
    · rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · push_cast
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : ((2 * j2 : ℤ) : ℝ) ≤ K := by exact_mod_cast h2
      push_cast at this
      linarith
  have hlog : ∀ {a b : ℝ} (c : ℝ), 0 < a → 0 < b →
      ∀ᶠ γ : ℝ in 𝓝[>] 0, c * (γ ^ a * |Real.log γ| ^ b) ≤ 1 := fun c ha hb ↦ by
    have := (ltpar_tendsto_rpow_mul_log ha hb).const_mul c
    rw [mul_zero] at this
    exact this.eventually_le_const one_pos
  have hbig : ∀ {c : ℝ}, 0 < c → ∀ B : ℝ, ∀ᶠ γ : ℝ in 𝓝[>] 0, B ≤ γ ^ (-c) := fun hc B ↦
    (ltpar_tendsto_rpow_neg hc).eventually_ge_atTop B
  have hle : ∀ {b : ℝ}, 0 < b → ∀ᶠ γ : ℝ in 𝓝[>] 0, γ ≤ b := fun hb ↦
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hb) fun γ h ↦ h.2.le
  have hev := ((hlog Cabk (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num : (0 : ℝ) < 7 / 2)).and
    ((ltpar_tendsto_rpow_zero (by norm_num : (0 : ℝ) < 1 / 3)).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 4))).and <|
    ((hlog Ct (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 6)).and <|
    (hbig (by norm_num : (0 : ℝ) < 1 / 16) (2 * (max (2 * sp) (3 * Cex) ^ (15 / 2 : ℝ)))).and <|
    (hlog (3 * Cρ) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)).and <|
    (hlog 4 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)).and <|
    (hbig (by norm_num : (0 : ℝ) < 1 / 500) ((3 ^ j2 : ℕ) : ℝ)).and <|
    (hle hγ₁).and <| (hle (by norm_num : (0 : ℝ) < 1 / 4)).and <|
    (hbig (by norm_num : (0 : ℝ) < 1 / 24) ((3 : ℝ) ^ (K₀ : ℝ))))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  have hu0 : 0 < u := hu
  obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := hsub ⟨hu0, le_rfl⟩
  refine ⟨u, K₀, hu0, h7, h8, le_max_left _ _, fun γ hγ hγu ↦ ?_⟩
  obtain ⟨⟨e1, e1b⟩, e2, e3, e4, e5, e6, -, -, e9⟩ := hsub ⟨hγ, hγu⟩
  have hγ1 : γ ≤ 1 := by linarith
  have hL : 0 ≤ |Real.log γ| := abs_nonneg _
  refine ⟨⟨?_, e1b⟩, ?_, ?_, ?_, ?_, ?_, fun K hK ↦ ⟨(hK1 K hK).1, ?_⟩⟩
  · have hs : √γ = γ ^ (1 / 3 : ℝ) * γ ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hγ, Real.sqrt_eq_rpow]; norm_num
    have := mul_le_mul_of_nonneg_left e1 (Real.rpow_nonneg hγ.le (1 / 3 : ℝ))
    calc Cabk * √γ * |Real.log γ| ^ (7 / 2 : ℝ)
        = γ ^ (1 / 3 : ℝ) * (Cabk * (γ ^ (1 / 6 : ℝ) * |Real.log γ| ^ (7 / 2 : ℝ))) := by
          rw [hs]; ring
      _ ≤ γ ^ (1 / 3 : ℝ) * 1 := this
      _ = _ := mul_one _
  · have e2' : Ct * (γ * |Real.log γ| ^ 6) ≤ 1 := by
      simpa [Real.rpow_natCast, Real.rpow_ofNat] using e2
    rw [mul_assoc]; exact e2'
  · have h1 := (ltpar_half_le_k hγ hγ1)
    have h2 : max (2 * sp) (3 * Cex) ^ (15 / 2 : ℝ) ≤ ltpar_k γ := by linarith
    have h0 : 0 ≤ max (2 * sp) (3 * Cex) := (by positivity : (0 : ℝ) ≤ 2 * sp).trans (le_max_left _ _)
    calc max (2 * sp) (3 * Cex) = (max (2 * sp) (3 * Cex) ^ (15 / 2 : ℝ)) ^ (2 / 15 : ℝ) := by
          rw [← Real.rpow_mul h0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h2 (by norm_num)
  · have e4' : 3 * Cρ * (γ ^ (1 / 2 : ℝ) * |Real.log γ|) ≤ 1 := by
      simpa [Real.rpow_one] using e4
    rw [Real.sqrt_eq_rpow]
    calc Cρ * γ ^ (1 / 2 : ℝ) * |Real.log γ| = (3 * Cρ * (γ ^ (1 / 2 : ℝ) * |Real.log γ|)) / 3 := by
          ring
      _ ≤ 1 / 3 := (div_le_div_iff_of_pos_right (by norm_num)).2 e4'
  · have e5' : 4 * (γ * |Real.log γ|) ≤ 1 := by simpa [Real.rpow_one] using e5
    calc γ * |Real.log γ| = (4 * (γ * |Real.log γ|)) / 4 := by ring
      _ ≤ 1 / 4 := (div_le_div_iff_of_pos_right (by norm_num)).2 e5'
  · have h0 : (0 : ℝ) < 3 ^ (K₀ : ℝ) := by positivity
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) h0 e9
    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos hγ] at h1
    have h2 : ((K₀ : ℤ) : ℝ) ≤ |logb 3 γ| / 24 := by
      push_cast
      have := neg_le_abs (logb 3 γ)
      linarith
    exact Int.cast_le.1 (h2.trans (Int.le_ceil _))
  · refine le_trans ?_ (Nat.cast_le.2 (le_min (Nat.le_floor ?_) (hK1 K hK).2))
    · exact_mod_cast hj2.le
    · exact_mod_cast e6

end LagrangianIntermittency.Invariance
