module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QuenchedIntermittency.Lower.Ninth.Real
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Real-variable facts for the lower rate of the forced scalar (Lemma 13.5(b))

Source: `sections/14-forced.tex:160`. The depth `k_N = ⌈(3/c₀) log(N+3)⌉`, for `c₀ ≤ 1`, does not
change the exponent of `𝒮⁰_p`, and the lower rate at the rational orders and at the right end point
of `[2, P]` gives it at every real order, by the monotonicity of the power means and the continuity
of `ξ` on `(2, P)`.
-/

public section

open Filter Topology Set QuenchedIntermittency

namespace ScalarMultifractal.Forced

private theorem tendsto_depth_div {c₀ : ℝ} (hc : 0 < c₀) (hc1 : c₀ ≤ 1) :
    Tendsto (fun N : ℕ ↦ (Ninth.depth c₀ N : ℝ) / N) atTop (𝓝 0) := by
  have h3 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 3) / ((N : ℝ) + 3)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h3
  have h2 := h1.const_mul (4 / c₀ * 4)
  rw [mul_zero] at h2
  refine squeeze_zero' (.of_forall fun N ↦ ?_) ?_ h2
  · refine div_nonneg (le_trans ?_ (Ninth.depth_ge N)) (Nat.cast_nonneg _)
    exact mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) N]))
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hl : 0 ≤ Real.log ((N : ℝ) + 3) := Real.log_nonneg (by linarith only [hN'])
    calc (Ninth.depth c₀ N : ℝ) / N ≤ 4 / c₀ * Real.log ((N : ℝ) + 3) / (((N : ℝ) + 3) / 4) := by
          gcongr
          · exact Ninth.depth_le hc hc1 N
          · linarith only [hN']
      _ = _ := by field_simp

/-- If `log₃ S_k / (k+2) → x`, then `3^{N(x-ε)} ≤ A S_{N - k_N}` for large `N`. -/
theorem eventually_rpow_le_mul_depth {S : ℕ → ℝ} {A x c₀ : ℝ} (hA : 0 < A) (hS : ∀ k, 0 < S k)
    (hc : 0 < c₀)
    (hc1 : c₀ ≤ 1) (h : Tendsto (fun k : ℕ ↦ Real.logb 3 (S k) / ((k : ℝ) + 2)) atTop (𝓝 x)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (3 : ℝ) ^ ((N : ℝ) * (x - ε)) ≤ A * S (N - Ninth.depth c₀ N).toNat := by
  have hD := tendsto_depth_div hc hc1
  have hle := Ninth.eventually_depth_le hc 0
  have hcast : ∀ᶠ N : ℕ in atTop, (((N - Ninth.depth c₀ N).toNat : ℕ) : ℝ) =
    N - Ninth.depth c₀ N := by
    filter_upwards [hle] with N hN
    have h1 : Ninth.depth c₀ N ≤
      N := by exact_mod_cast (by linarith only [hN] : (Ninth.depth c₀ N : ℝ) ≤ N)
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 h1)
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hratio : Tendsto (fun N : ℕ ↦ (((N - Ninth.depth c₀ N).toNat : ℝ) + 2) / N) atTop (𝓝 1) := by
    have h1 := ((hD.const_sub 1).add (hinv.const_mul 2))
    rw [sub_zero, mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hcast, eventually_ge_atTop 1] with N hN hN1
    have hN' : (N : ℝ) ≠ 0 := by positivity
    rw [hN]
    field_simp
  have hj : Tendsto (fun N : ℕ ↦ (N - Ninth.depth c₀ N).toNat) atTop atTop := by
    refine tendsto_natCast_atTop_iff (R := ℝ).1 ?_
    have h1 : Tendsto (fun N : ℕ ↦ (((N - Ninth.depth c₀ N).toNat : ℝ) + 2) / N * N) atTop atTop :=
      hratio.pos_mul_atTop one_pos tendsto_natCast_atTop_atTop
    refine (tendsto_atTop_add_const_right _ (-2) h1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN' : (N : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hlim := ((h.comp hj).mul hratio).add (hinv.const_mul (Real.logb 3 A))
  rw [mul_one, mul_zero, add_zero] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self x hε)), eventually_ge_atTop 1]
    with N hN hN1
  have hN' : (0 : ℝ) < N := by positivity
  set j := (N - Ninth.depth c₀ N).toNat
  have hj0 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have e : Real.logb 3 (S j) / ((j : ℝ) + 2) * (((j : ℝ) + 2) / N) + Real.logb 3 A * (N : ℝ)⁻¹ =
      Real.logb 3 (A * S j) / N := by
    rw [Real.logb_mul hA.ne' (hS j).ne']
    field_simp
    ring
  simp only [Function.comp_apply] at hN
  rw [e, lt_div_iff₀ hN', Real.lt_logb_iff_rpow_lt (by norm_num) (mul_pos hA (hS j)),
    mul_comm] at hN
  exact hN.le

/-- **From rational orders to real orders.** `F r N` is the mean of the powers of order `r`. The
lower rate `ξ` at the rational orders of `[2, P]` and at `P` gives the lower rate at every order of
`[2, P]`, for `ξ` convex. -/
theorem lower_rate_of_rat {P : ℝ} {ξ : ℝ → ℝ} (hξ : ConvexOn ℝ (Icc 2 P) ξ) {F : ℝ → ℕ → ℝ}
    (hF : ∀ r p : ℝ, 0 < r → r ≤ p → ∀ N, F r N ^ (p / r) ≤ F p N)
    (h : ∀ p ∈ Icc 2 P, (p = P ∨ ∃ q : ℚ, p = q) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, (3 : ℝ) ^ ((N : ℝ) * (ξ p - ε)) ≤ F p N) :
    ∀ p ∈ Icc 2 P, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (3 : ℝ) ^ ((N : ℝ) * (ξ p - ε)) ≤ F p N := by
  intro p hp ε hε
  rcases hp.1.eq_or_lt with rfl | hp2
  · exact h 2 hp (.inr ⟨2, by norm_num⟩) ε hε
  rcases hp.2.eq_or_lt with rfl | hpP
  · exact h p hp (.inl rfl) ε hε
  have hp0 : 0 < p := by linarith only [hp2]
  have hcont : ContinuousAt ξ p :=
    ((hξ.subset Ioo_subset_Icc_self (convex_Ioo 2 P)).continuousOn isOpen_Ioo).continuousAt
      (Ioo_mem_nhds hp2 hpP)
  have hc : ContinuousAt (fun q ↦ (ξ q - ε / 2) * (p / q)) p :=
    (hcont.sub continuousAt_const).mul (continuousAt_const.div continuousAt_id hp0.ne')
  have hlt : ξ p - ε < (ξ p - ε / 2) * (p / p) := by rw [div_self hp0.ne']; linarith only [hε]
  obtain ⟨u, v, huv, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hc.eventually (lt_mem_nhds hlt))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt huv.1 hp2)
  have hq2' : (2 : ℝ) < q := (le_max_right _ _).trans_lt hq1
  have hq0 : (0 : ℝ) < q := by linarith only [hq2']
  have hq : ξ p - ε < (ξ q - ε / 2) * (p / q) :=
    hsub ⟨(le_max_left _ _).trans_lt hq1, hq2.trans huv.2⟩
  filter_upwards [h q ⟨hq2'.le, hq2.le.trans hp.2⟩ (.inr ⟨q, rfl⟩) (ε / 2) (half_pos hε)] with N hN
  calc (3 : ℝ) ^ ((N : ℝ) * (ξ p - ε)) ≤ (3 : ℝ) ^ ((N : ℝ) * ((ξ q - ε / 2) * (p / q))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left hq.le (Nat.cast_nonneg _))
    _ = ((3 : ℝ) ^ ((N : ℝ) * (ξ q - ε / 2))) ^ (p / q) := by
      rw [← Real.rpow_mul (by norm_num), mul_assoc]
    _ ≤ F q N ^ (p / q) := Real.rpow_le_rpow (by positivity) hN (by positivity)
    _ ≤ F p N := hF q p hq0 hq2.le N

/-- A lower rate does not see a shift of the scales. -/
theorem lower_rate_shift {F : ℤ → ℝ} {a : ℝ} (t : ℤ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, (3 : ℝ) ^ ((N : ℝ) * (a - ε)) ≤ F N) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, (3 : ℝ) ^ ((N : ℝ) * (a - ε)) ≤ F (N + t) := by
  intro ε hε
  have hT : Tendsto (fun N : ℤ ↦ N + t) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hR : Tendsto (fun N : ℤ ↦ (N : ℝ) * (ε / 2)) atTop atTop :=
    tendsto_intCast_atTop_atTop.atTop_mul_const (half_pos hε)
  filter_upwards [hT.eventually (h (ε / 2) (half_pos hε)),
    hR.eventually_ge_atTop (-(t * (a - ε / 2)))] with N h1 h2
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans h1
  push_cast
  linarith only [h2]

end ScalarMultifractal.Forced
