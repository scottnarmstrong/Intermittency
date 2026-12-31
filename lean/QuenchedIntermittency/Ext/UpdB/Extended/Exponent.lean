module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QuenchedIntermittency.Ext.UpdB.Extended.Root
import IntermittentField.Exponents.Conventions.Frob.Zero
import QuenchedIntermittency.Common.Rates.LogRateMul

/-!
# The common logarithmic rate of `𝒮⁰_p(N)` and of its smoothed majorant

`sections/12-order.tex:67-115`. From the joining inequality for `𝒮⁰_p(N) ^ (1 / p)`, the sequences
`𝒮⁰_p(N)` and `F(N) ^ p` have the same rate `ξ_p`, which is the same for all unit `e'`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The rates of two positive sequences are ordered when their quotient is at most a factor of
rate `0`. -/
theorem order_rate_le_of_mul {u v b : ℕ → ℝ} {x y : ℝ} (hu : ∀ k, 0 < u k) (hv : ∀ k, 0 < v k)
    (hb : ∀ k, 0 < b k) (h : ∀ᶠ k in atTop, u k ≤ b k * v k)
    (hx : Tendsto (fun k : ℕ ↦ Real.logb 3 (u k) / ((k : ℝ) + 2)) atTop (𝓝 x))
    (hy : Tendsto (fun k : ℕ ↦ Real.logb 3 (v k) / ((k : ℝ) + 2)) atTop (𝓝 y))
    (hb₀ : Tendsto (fun k : ℕ ↦ Real.logb 3 (b k) / ((k : ℝ) + 2)) atTop (𝓝 0)) : x ≤ y := by
  have hsum := hb₀.add hy
  rw [zero_add] at hsum
  refine le_of_tendsto_of_tendsto hx hsum (h.mono fun k hk ↦ ?_)
  beta_reduce
  rw [← add_div, ← Real.logb_mul (hb k).ne' (hv k).ne']
  exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num) (hu k) hk) (by positivity)

/-- A constant has rate `0`. -/
theorem order_tendsto_logb_const (c : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.logb 3 c / ((k : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- The rate of `3 ^ (c (k + 2))` is `c`. -/
theorem order_tendsto_logb_exp (c : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.logb 3 ((3 : ℝ) ^ (c * ((k : ℝ) + 2))) / ((k : ℝ) + 2)) atTop
      (𝓝 c) := by
  simpa using Common.qicommon_tendsto_logb_polyExp one_pos 0 c

private theorem rate_rpow {u : ℕ → ℝ} {L : ℝ} (p : ℝ) (hu : ∀ n, 0 < u n)
    (h : Tendsto (fun n : ℕ ↦ Real.log (u n) / n) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ Real.logb 3 (u (k + 2) ^ p) / ((k : ℝ) + 2)) atTop
      (𝓝 (p / Real.log 3 * L)) := by
  refine ((h.comp (tendsto_add_atTop_nat 2)).const_mul (p / Real.log 3)).congr fun k ↦ ?_
  simp only [Function.comp_apply, Real.logb, Real.log_rpow (hu _), Nat.cast_add, Nat.cast_ofNat]
  ring

/-- The exponent `ξ_p` as the rate of `𝒮⁰_p(N)` and of `F(N) ^ p`, for every unit `e'`. -/
theorem order_exists_rate (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {B : ℕ}
    (hjoin : ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)),
      ∃ K : ℝ, 1 ≤ K ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ a b t : ℕ, 2 ≤ a → 2 ≤ b →
        (3 : ℝ) ^ a ≤ K * ((a + b + t : ℕ) + 3 : ℝ) ^ (B + 2) ∨ (3 : ℝ) ^ b ≤ K ∨
          orderRoot M e' p (a + b + t) ≤ K * ((a + b + t : ℕ) + 3 : ℝ) ^ (B + 2) *
            orderRoot M e' p (b + t) * orderF M e' p a + K) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)),
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ x : ℝ, ∀ e' : Vec d, vecNorm e' = 1 →
        (∀ N : ℕ, 3 / 4 ≤ orderRoot M e' p N ∧ orderRoot M e' p N ≤ orderF M e' p N ∧
          exexistSeq M e' p N = ENNReal.ofReal (orderRoot M e' p N ^ p)) ∧
        Tendsto (fun k : ℕ ↦ Real.logb 3 (orderRoot M e' p (k + 2) ^ p) / ((k : ℝ) + 2)) atTop
          (𝓝 x) ∧
        Tendsto (fun k : ℕ ↦ Real.logb 3 (orderF M e' p (k + 2) ^ p) / ((k : ℝ) + 2)) atTop
          (𝓝 x) := by
  obtain ⟨γ₁, hγ₁, HJ⟩ := hjoin
  obtain ⟨γ₂, hγ₂, HB⟩ := orderRoot_bounds d hd cstar hcstar hδ
  obtain ⟨γ₃, hγ₃, HF⟩ := exconv_frob_zero d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle p hp M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hle₁, hle₂, hle₃⟩ := hle
  obtain ⟨K₁, hK₁, HJ⟩ := HJ γ hγ hle₁ p hp
  obtain ⟨K₂, hK₂, HB⟩ := HB γ hγ hle₂ p hp
  have hp₀ : 0 < p := by linarith only [hp.1]
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hrate (e' : Vec d) (he : vecNorm e' = 1) : ∃ x : ℝ,
      (∀ N : ℕ, 3 / 4 ≤ orderRoot M e' p N ∧ orderRoot M e' p N ≤ orderF M e' p N ∧
        exexistSeq M e' p N = ENNReal.ofReal (orderRoot M e' p N ^ p)) ∧
      Tendsto (fun k : ℕ ↦ Real.logb 3 (orderRoot M e' p (k + 2) ^ p) / ((k : ℝ) + 2)) atTop
        (𝓝 x) ∧
      Tendsto (fun k : ℕ ↦ Real.logb 3 (orderF M e' p (k + 2) ^ p) / ((k : ℝ) + 2)) atTop
        (𝓝 x) := by
    obtain ⟨heq, hmono, hlow, hup⟩ := HB M hM hrot e' he
    have h₀ (n : ℕ) : 0 ≤ orderRoot M e' p n := (by norm_num : (0 : ℝ) ≤ 3 / 4).trans (hlow n)
    have hK : 1 ≤ K₁ + K₂ := by linarith only [hK₁, hK₂]
    have hK₁₀ : K₁ ≤ K₁ + K₂ := by linarith only [hK₂]
    have hF₀ (n : ℕ) : orderRoot M e' p n ≤ orderF M e' p n :=
      orderSmooth_self_le h₀ orderWeight_pos (by positivity) orderGrowth_mul_weight_lt_one hup n
    obtain ⟨L, -, -, h₁, h₂⟩ := orderSmooth_exists_rate (r := orderWeight) (B := B) hmono hlow
      third_le_orderWeight orderWeight_lt_one (Real.one_le_rpow (by norm_num) (by norm_num))
      orderGrowth_sq_mul_weight.le hK
      (fun n ↦ (hup n).trans (mul_le_mul_of_nonneg_right (by linarith only [hK₁]) (by positivity)))
      (fun a b t ha hb ↦ (HJ M hM hrot e' he a b t ha hb).imp
        (fun h ↦ h.trans (mul_le_mul_of_nonneg_right hK₁₀ (by positivity)))
        (Or.imp (fun h ↦ h.trans hK₁₀) fun h ↦ h.trans (add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₁₀
            (by positivity)) (h₀ _)) ((h₀ _).trans (hF₀ _))) hK₁₀)))
    exact ⟨_, fun N ↦ ⟨hlow N, hF₀ N, heq N⟩,
      rate_rpow p (fun n ↦ (by norm_num : (0 : ℝ) < 3 / 4).trans_le (hlow n)) h₁,
      rate_rpow p (fun n ↦ (by norm_num : (0 : ℝ) < 3 / 4).trans_le ((hlow n).trans (hF₀ n))) h₂⟩
  have hdir {e' e'' : Vec d} (he' : vecNorm e' = 1) (he'' : vecNorm e'' = 1) {x y : ℝ}
      (hx : Tendsto (fun k : ℕ ↦ Real.logb 3 (orderRoot M e'' p (k + 2) ^ p) / ((k : ℝ) + 2)) atTop
        (𝓝 x))
      (hy : Tendsto (fun k : ℕ ↦ Real.logb 3 (orderRoot M e' p (k + 2) ^ p) / ((k : ℝ) + 2)) atTop
        (𝓝 y)) : x ≤ y := by
    obtain ⟨heq', -, hlow', -⟩ := HB M hM hrot e' he'
    obtain ⟨heq'', -, hlow'', -⟩ := HB M hM hrot e'' he''
    have hpos' (k : ℕ) : 0 < orderRoot M e' p (k + 2) ^ p :=
      Real.rpow_pos_of_pos ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (hlow' _)) _
    have hpos'' (k : ℕ) : 0 < orderRoot M e'' p (k + 2) ^ p :=
      Real.rpow_pos_of_pos ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (hlow'' _)) _
    refine order_rate_le_of_mul (b := fun _ ↦ (d : ℝ) ^ (p / 2)) hpos'' hpos'
      (fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ ?_) hx hy (order_tendsto_logb_const _)
    have h := HF γ hγ hle₃ M hM hrot e' e'' he' he'' p hp.1 0 (-((k + 2 : ℕ) : ℤ))
      (by push_cast; omega)
    rw [exexistSeq_eq M _ p (n := k + 2) _ (by ring), exexistSeq_eq M _ p (n := k + 2) _ (by ring),
      heq', heq'', ← ENNReal.ofReal_mul (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (hpos' k).le)).1 (h.1.trans h.2)
  have he₀ : vecNorm (Pi.single 0 1 : Vec d) = 1 := by simp [vecNorm]
  obtain ⟨x, -, hx, -⟩ := hrate _ he₀
  refine ⟨x, fun e' he ↦ ?_⟩
  obtain ⟨y, h₁, h₂, h₃⟩ := hrate e' he
  obtain rfl : y = x := le_antisymm (hdir he₀ he h₂ hx) (hdir he he₀ hx h₂)
  exact ⟨h₁, h₂, h₃⟩

end QuenchedIntermittency
