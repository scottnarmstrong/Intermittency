module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Moments of the error `δ` and the first limit of the equipartition at `ν = 0` (09:6)

A nonnegative function whose `L^q` norm is at most `ε` has `∫⁻ δ^q ≤ ε^q`
(`zdiss_lintegral_rpow_le`) and integral at most `ε` for `q = 1` (`zdiss_integral_le`); if
`∫ Z_N → 1` and `|Z_N − W_N| ≤ δ_N` with `‖δ_N‖_{L¹} ≤ 1/N`, then `∫ W_N → 1`
(`zdiss_tendsto_integral`).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace IntermittentField

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A nonnegative function with `L^q` norm at most `ε` has `∫⁻ ofReal (δ^q) ≤ ofReal (ε^q)`. -/
theorem zdiss_lintegral_rpow_le {P : Measure Ω} {δ : Ω → ℝ} (h0 : ∀ ω, 0 ≤ δ ω)
    (hm : AEMeasurable δ P) {q ε : ℝ} (hq : 0 < q) (hε : 0 ≤ ε)
    (h : eLpNorm δ (ENNReal.ofReal q) P ≤ ENNReal.ofReal ε) :
    ∫⁻ ω, ENNReal.ofReal (δ ω ^ q) ∂P ≤ ENNReal.ofReal (ε ^ q) := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le] at h
  have e : ∫⁻ ω, ENNReal.ofReal (δ ω ^ q) ∂P = ∫⁻ ω, ‖δ ω‖ₑ ^ q ∂P :=
    lintegral_congr fun ω ↦ by
      rw [Real.enorm_eq_ofReal (h0 ω), ENNReal.ofReal_rpow_of_nonneg (h0 ω) hq.le]
  rw [e, lintegral_rpow_enorm_eq_rpow_eLpNorm' hq, ← ENNReal.ofReal_rpow_of_nonneg hε hq.le]
  exact ENNReal.rpow_le_rpow h hq.le

/-- A nonnegative function with `L¹` norm at most `ε` is integrable with integral at most `ε`. -/
theorem zdiss_integral_le {P : Measure Ω} {δ : Ω → ℝ} (h0 : ∀ ω, 0 ≤ δ ω)
    (hm : AEMeasurable δ P) {ε : ℝ} (hε : 0 ≤ ε) (h : eLpNorm δ 1 P ≤ ENNReal.ofReal ε) :
    Integrable δ P ∧ ∫ ω, δ ω ∂P ≤ ε := by
  have h1 := zdiss_lintegral_rpow_le h0 hm one_pos hε (by simpa using h)
  simp only [Real.rpow_one] at h1
  have hi : Integrable δ P := ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall h0)).2 (h1.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hε h1

/-- **The first limit transfers** (09:6): if `∫ Z_N → 1`, `|Z_N − W_N| ≤ δ_N`, and
`‖δ_N‖_{L¹} ≤ 1/N` eventually, with `W_N` a.e. strongly measurable, then `∫ W_N → 1`. -/
theorem zdiss_tendsto_integral {P : ℕ → Measure Ω} {Z W δ : ℕ → Ω → ℝ}
    (hZ : Tendsto (fun N ↦ ∫ ω, Z N ω ∂P N) atTop (𝓝 1))
    (hW : ∀ᶠ N in atTop, AEStronglyMeasurable (W N) (P N)) (h0 : ∀ N ω, 0 ≤ δ N ω)
    (hm : ∀ᶠ N in atTop, AEMeasurable (δ N) (P N)) (hd : ∀ N ω, |Z N ω - W N ω| ≤ δ N ω)
    (hδ : ∀ᶠ N : ℕ in atTop, eLpNorm (δ N) 1 (P N) ≤ ENNReal.ofReal (1 / N)) :
    Tendsto (fun N ↦ ∫ ω, W N ω ∂P N) atTop (𝓝 1) := by
  have hint : ∀ᶠ N in atTop, Integrable (Z N) (P N) := by
    filter_upwards [hZ.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0))] with N hN
    by_contra hc
    exact hN (integral_undef hc)
  have hsmall : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hdiff : Tendsto (fun N ↦ ∫ ω, W N ω ∂P N - ∫ ω, Z N ω ∂P N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [hint, hW, hδ, hm, eventually_ge_atTop 1] with N hZi hWm hδN hmN hN1
    obtain ⟨hδi, hδint⟩ := zdiss_integral_le (h0 N) hmN (by positivity) hδN
    have hWi : Integrable (W N) (P N) := by
      refine (hZi.norm.add hδi).mono' hWm (Eventually.of_forall fun ω ↦ ?_)
      have h1 := abs_le.1 (hd N ω)
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2, le_abs_self (Z N ω), neg_abs_le (Z N ω)]
    rw [← integral_sub hWi hZi, Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ abs_nonneg _) hδi
      (Eventually.of_forall fun ω ↦ ?_)).trans hδint
    show |W N ω - Z N ω| ≤ δ N ω
    rw [abs_sub_comm]
    exact hd N ω
  simpa using hdiff.add hZ |>.congr fun N ↦ by ring

end IntermittentField
