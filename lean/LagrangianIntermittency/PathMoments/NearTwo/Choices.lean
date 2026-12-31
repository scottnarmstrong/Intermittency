module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import LagrangianIntermittency.PathMoments.Parameters.Threshold

/-!
# The choice of the parameters `K`, `J`, `γ_ε` (`sections/08-two.tex:74–82`)

First `K = k + 2` with `α_± = (1 ± 2·3^{−k})^d` close to `1`, then `J` with `δ_ex` small, and `γ`
last, with `π_γ` small since `γ |log γ|^6` is small. The final line of the proof of Theorem 3.5 is
`ljnear_arith`.
-/

public section

open Filter Real
open scoped Topology

namespace LagrangianIntermittency.PathMoments

/-- The choice of `K = k + 2` (08:76): `α_± = (1 ± 2/3^k)^d` is within `η/16` of `1`. -/
theorem ljnear_choose_K (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, 1 ≤ k ∧ (1 + 2 / (3 : ℝ) ^ k) ^ d ≤ 1 + η / 16 ∧
      1 - η / 16 ≤ (1 - 2 / (3 : ℝ) ^ k) ^ d := by
  have h0 : Tendsto (fun k : ℕ ↦ 2 / (3 : ℝ) ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).const_div_atTop 2
  have hp : Tendsto (fun k : ℕ ↦ (1 + 2 / (3 : ℝ) ^ k) ^ d) atTop (𝓝 1) := by
    simpa using (h0.const_add 1).pow d
  have hm : Tendsto (fun k : ℕ ↦ (1 - 2 / (3 : ℝ) ^ k) ^ d) atTop (𝓝 1) := by
    simpa using (h0.const_sub 1).pow d
  obtain ⟨k, hk1, hkp, hkm⟩ := ((eventually_ge_atTop 1).and
    ((hp.eventually_le_const (show (1 : ℝ) < 1 + η / 16 by linarith)).and
      (hm.eventually_const_le (show 1 - η / 16 < (1 : ℝ) by linarith)))).exists
  exact ⟨k, hk1, hkp, hkm⟩

/-- The choice of `J` (08:76): `9^J ≥ 3 C_ex` and `δ_ex = exp(−c_ex 9^J) ≤ β`. -/
theorem ljnear_choose_J (Cex : ℝ) {cex β : ℝ} (hc : 0 < cex) (hβ : 0 < β) :
    ∃ J : ℕ, 3 * Cex ≤ 9 ^ J ∧ rexp (-(cex * 9 ^ J)) ≤ β := by
  have h9 : Tendsto (fun J : ℕ ↦ (9 : ℝ) ^ J) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have he : Tendsto (fun J : ℕ ↦ rexp (-(cex * 9 ^ J))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h9.const_mul_atTop hc))
  exact ((h9.eventually_ge_atTop _).and (he.eventually_le_const hβ)).exists

/-- The choice of `γ_ε` (08:76): `π_γ = N exp(−A/(C γ |log γ|^6))` is small for small `γ`. The
smallness of `γ |log γ|^6` is read off the threshold of §12 (`ljmpar_exists_threshold`), and then
`exp(−y) ≤ 1/y`. -/
theorem ljnear_choose_gamma {A C β N : ℝ} (hA : 0 < A) (hC : 0 < C) (hβ : 0 < β) (hN : 0 < N) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      N * rexp (-(A / (C * γ * |log γ| ^ 6))) ≤ β := by
  set T := N * C / (8 * (β * A)) with hT
  obtain ⟨γ₀, h0, h32, H⟩ := ljmpar_exists_threshold (κ := 1) (csharp := 1) (γthr := 1)
    (Creg := 1) (cloc := 1) (by norm_num) one_pos one_pos one_pos one_pos 0 0 0 0 T 1 1 0
  refine ⟨γ₀, h0, fun γ hγ hle ↦ ?_⟩
  obtain ⟨-, -, h4, -, -, -, -, -, -, -, -, -, hlast⟩ := H γ hγ hle
  have hlog : log γ ≠ 0 := (log_neg hγ (by linarith)).ne
  set u := C * γ * |log γ| ^ 6 with hu
  have hu0 : 0 < u := by positivity
  have h1 : u ≤ β * A / N := by
    have h2 : 8 * T * (γ * |log γ| ^ 6) ≤ 1 := by
      have h3 := mul_le_mul_of_nonneg_left h4
        (show 0 ≤ 2 * T * (γ * |log γ| ^ 6) by positivity)
      linarith
    have e : 8 * T * (γ * |log γ| ^ 6) = u / (β * A / N) := by
      rw [hT, hu]
      field_simp
    rwa [e, div_le_one (by positivity)] at h2
  have h5 : rexp (-(A / u)) ≤ u / A := by
    rw [exp_neg, ← inv_div A u]
    exact inv_anti₀ (div_pos hA hu0) (le_trans (by linarith) (add_one_le_exp _))
  calc N * rexp (-(A / u)) ≤ N * (β * A / N / A) :=
        mul_le_mul_of_nonneg_left (h5.trans (div_le_div_of_nonneg_right h1 hA.le)) hN.le
    _ = β := by field_simp

/-- The last display of the proof of Theorem 3.5 (08:78–81). -/
theorem ljnear_arith {E a b x y q p δ η N : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hN : 1 ≤ N)
    (_ha0 : 0 ≤ a) (ha : a ≤ 1 + η / 16) (hb : 1 - η / 16 ≤ b) (hx0 : 0 ≤ x) (hx : x ≤ η / 32)
    (hy : y ≤ 2) (hq : q ≤ 2 * (η / (32 * N))) (hp : p ≤ (η / (32 * N)) ^ 2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ η / (32 * N))
    (hupper : E ≤ 2 * a * (1 + x) + 2 * N * δ * y + 2 * N * q)
    (hlower : 2 * (1 - δ) * b * (1 - p - x) ≤ E) : |E - 2| ≤ η := by
  have hN0 : 0 < N := one_pos.trans_le hN
  set β := η / (32 * N) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hNβ : N * β = η / 32 := by
    rw [hβ]
    field_simp
  have hβη : β ≤ η / 32 := by
    nlinarith [mul_le_mul_of_nonneg_right hN hβ0]
  have hβ1 : β ≤ 1 := hβη.trans (by linarith)
  have hp' : p ≤ η / 32 := hp.trans (by nlinarith)
  have hT1 : 2 * N * δ * y ≤ η / 8 := by
    have h1 : 2 * N * δ * y ≤ 2 * N * δ * 2 := mul_le_mul_of_nonneg_left hy (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hδ hN0.le
    linarith
  have hT2 : 2 * N * q ≤ η / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 2 * N by positivity)
    linarith
  have hT3 : 2 * a * (1 + x) ≤ 2 * (1 + η / 16) * (1 + η / 32) := by
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hL : 2 * (1 - η / 32) * (1 - η / 16) * (1 - η / 16) ≤ 2 * (1 - δ) * b * (1 - p - x) := by
    have e1 : 1 - η / 32 ≤ 1 - δ := by linarith
    have e2 : 1 - η / 16 ≤ 1 - p - x := by linarith
    have e3 : 0 ≤ 1 - η / 16 := by linarith
    have e4 : 0 ≤ 1 - η / 32 := by linarith
    exact mul_le_mul (mul_le_mul (by linarith) hb e3 (by linarith)) e2 e3
      (mul_nonneg (mul_nonneg zero_le_two (e4.trans e1)) (e3.trans hb))
  have hη2 : η ^ 2 ≤ η := by nlinarith
  have hη3 : η ^ 3 ≤ η := by nlinarith [mul_le_mul_of_nonneg_left hη2 hη.le]
  rw [abs_le]
  constructor
  · have h3 : 0 ≤ η ^ 3 := by positivity
    nlinarith [hL, hlower, sq_nonneg η]
  · nlinarith [hupper, hT1, hT2, hT3]

end LagrangianIntermittency.PathMoments
