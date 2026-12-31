module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The `ε`-forms of `liminf` and `limsup` (`sections/04:105-113`)

Abstract versions of Steps 2 and 3 of the proof of Theorem 3.11: from the bounds of Lemma 4.4 at
every term of the sequence (with `H N → ∞`, `δ N` the error of (e.sim.input) and a fixed `K₀`)
to eventual bounds `Pr N ≤ e^{H (-I + θ + ε)}` and `e^{H (-(I + …) - ε)} ≤ Pr N`. -/

public section

open Filter
open scoped ENNReal

namespace LagrangianIntermittency.WingsGradient

variable {b K₀ p : ℝ} {Pr : ℕ → ℝ≥0∞} {H δ : ℕ → ℝ}

/-- Lemma 4.4(i) along a sequence with `H → ∞`. -/
theorem liwa_upper_eventually (hH : Tendsto H atTop atTop)
    (hup : ∀ᶠ N in atTop, 0 < H N →
      Pr N ≤ ENNReal.ofReal (Real.exp (-(b / 2 - δ N) * p ^ 2 * H N + K₀)))
    {θ ε : ℝ} (hε : 0 < ε) (hδ : ∀ᶠ N in atTop, δ N * p ^ 2 ≤ θ) :
    ∀ᶠ N in atTop, Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-(b / 2 * p ^ 2) + θ + ε))) := by
  filter_upwards [hH.eventually_gt_atTop 0, (hH.const_mul_atTop hε).eventually_ge_atTop (K₀),
    hδ, hup] with N h0 h1 h2 h3
  refine (h3 h0).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  nlinarith [mul_le_mul_of_nonneg_right h2 h0.le]

/-- Lemma 4.4(ii) along a sequence with `H → ∞`, at a fixed tilt `s`. -/
theorem liwa_lower_eventually (hb : 0 < b) (hH : Tendsto H atTop atTop)
    (hlow : ∀ᶠ N in atTop, 0 < H N → ∀ s : ℝ, 0 < s → 3 * s ≤ p →
      2 * δ N * (p + 3 * s) ^ 2 * H N + 2 * (K₀) + Real.log 4 ≤ b / 2 * s ^ 2 * H N →
      ENNReal.ofReal (Real.exp (-(b / 2 * p ^ 2 + 3 * b * p * s + 4 * b * s ^ 2 +
        δ N * (p + 2 * s) ^ 2) * H N - K₀ - Real.log 2)) ≤ Pr N)
    {s θ ε : ℝ} (hs : 0 < s) (hs3 : 3 * s ≤ p) (hε : 0 < ε)
    (hc : ∀ᶠ N in atTop, 4 * (δ N * (p + 3 * s) ^ 2) ≤ b / 2 * s ^ 2)
    (hδ : ∀ᶠ N in atTop, δ N * (p + 2 * s) ^ 2 ≤ θ) :
    ∀ᶠ N in atTop, ENNReal.ofReal (Real.exp (H N * (-(b / 2 * p ^ 2 + 3 * b * p * s +
      4 * b * s ^ 2 + θ) - ε))) ≤ Pr N := by
  have hs2 : 0 < b / 4 * s ^ 2 := by positivity
  filter_upwards [hH.eventually_gt_atTop 0, (hH.const_mul_atTop hs2).eventually_ge_atTop
    (2 * (K₀) + Real.log 4), (hH.const_mul_atTop hε).eventually_ge_atTop (K₀ + Real.log 2),
    hc, hδ, hlow] with N h0 hA hB hc' hδ' hl
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (hl h0 s hs hs3 ?_)
  · nlinarith [mul_le_mul_of_nonneg_right hδ' h0.le]
  · nlinarith [mul_le_mul_of_nonneg_right hc' h0.le]

/-- `p ≤ c (γ h)^{-1/2}` eventually, if `γ h → 0` (`sections/04:112`). -/
theorem liwa_eventually_range {c p : ℝ} (hc : 0 < c) (hp : 0 < p) {u : ℕ → ℝ} (hu0 : ∀ᶠ N in atTop, 0 < u N)
    (hu : Tendsto u atTop (nhds 0)) : ∀ᶠ N in atTop, p ≤ c * u N ^ (-(1 / 2 : ℝ)) := by
  have hη : 0 < (c / p) ^ 2 := by positivity
  filter_upwards [hu.eventually (ge_mem_nhds hη), hu0] with N hN hN0
  rw [Real.rpow_neg hN0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀
    (Real.sqrt_pos.2 hN0)]
  have := (Real.sqrt_le_iff.2 ⟨by positivity, hN⟩ : Real.sqrt (u N) ≤ c / p)
  rw [le_div_iff₀ hp] at this
  linarith

end LagrangianIntermittency.WingsGradient
