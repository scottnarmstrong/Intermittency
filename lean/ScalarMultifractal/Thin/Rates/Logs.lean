module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-! # Logarithmic rates (Theorem 3.14)

Source: `sections/09-thin.tex`, proof of Theorem 3.14. The bounds `H⁻¹ log x ≥ b` and `H⁻¹ log x ≤ b` in the extended
reals are `x ≥ e^{bH}` and `x ≤ e^{bH}`, and the heights `H_n → ∞` absorb constants. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Thin.Rates

private theorem mul_inv_eq_div (L : EReal) (H : ℝ) : L * ((H⁻¹ : ℝ) : EReal) = L / (H : EReal) := by
  rw [EReal.div_eq_inv_mul, ← EReal.coe_inv, mul_comm]

private theorem log_exp (r : ℝ) : ENNReal.log (ENNReal.ofReal (Real.exp r)) = (r : EReal) := by
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]

/-- `b ≤ H⁻¹ log x` means `e^{bH} ≤ x`. -/
theorem le_rate_iff {x : ℝ≥0∞} {H b : ℝ} (hH : 0 < H) :
    (b : EReal) ≤ ENNReal.log x * ((H⁻¹ : ℝ) : EReal) ↔ ENNReal.ofReal (Real.exp (b * H)) ≤ x := by
  rw [mul_inv_eq_div, EReal.le_div_iff_mul_le (EReal.coe_pos.2 hH) (EReal.coe_ne_top H), ← EReal.coe_mul, ← log_exp,
    ENNReal.log_le_log_iff]

/-- `H⁻¹ log x ≤ b` means `x ≤ e^{bH}`. -/
theorem rate_le_iff {x : ℝ≥0∞} {H b : ℝ} (hH : 0 < H) :
    ENNReal.log x * ((H⁻¹ : ℝ) : EReal) ≤ (b : EReal) ↔ x ≤ ENNReal.ofReal (Real.exp (b * H)) := by
  rw [mul_inv_eq_div, EReal.div_le_iff_le_mul (EReal.coe_pos.2 hH) (EReal.coe_ne_top H), mul_comm (H : EReal),
    ← EReal.coe_mul, ← log_exp, ENNReal.log_le_log_iff]

/-- A factor `c > 0` costs an arbitrarily small rate. -/
theorem exp_le_mul_exp {c a v : ℝ} (hc : 0 < c) (hv : 0 < v) {H : ℝ} (hH : -Real.log c / v ≤ H) :
    Real.exp ((a - v) * H) ≤ c * Real.exp (a * H) := by
  rw [div_le_iff₀ hv] at hH
  nth_rewrite 1 [← Real.exp_log hc]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith only [hH])

/-- A finite factor costs an arbitrarily small rate. -/
theorem exists_mul_exp_le {C : ℝ≥0∞} (hC : C ≠ ⊤) {v : ℝ} (hv : 0 < v) : ∃ H₀ : ℝ, ∀ a H : ℝ, H₀ ≤ H →
    C * ENNReal.ofReal (Real.exp (a * H)) ≤ ENNReal.ofReal (Real.exp ((a + v) * H)) := by
  have hc : 0 < C.toReal + 1 := by positivity
  refine ⟨Real.log (C.toReal + 1) / v, fun a H hH ↦ ?_⟩
  rw [div_le_iff₀ hv] at hH
  calc C * ENNReal.ofReal (Real.exp (a * H)) ≤ ENNReal.ofReal (C.toReal + 1) * ENNReal.ofReal (Real.exp (a * H)) := by
        gcongr
        exact ENNReal.le_ofReal_iff_toReal_le hC hc.le |>.2 (by linarith only)
    _ = ENNReal.ofReal (Real.exp (Real.log (C.toReal + 1) + a * H)) := by
        rw [← ENNReal.ofReal_mul hc.le, Real.exp_add, Real.exp_log hc]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith only [hH]))

/-- An upper limit which is at most `c + η` for all `η > 0`. -/
theorem limsup_rate_le {f : ℕ → EReal} {c : ℝ} (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, f n ≤ ((c + η : ℝ) : EReal)) :
    limsup f atTop ≤ (c : EReal) := by
  have h1 : Tendsto (fun η : ℝ ↦ ((c + η : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (c : EReal)) := by
    have h2 : Continuous fun η : ℝ ↦ ((c + η : ℝ) : EReal) := continuous_coe_real_ereal.comp (by fun_prop)
    have h3 := h2.tendsto 0
    rw [add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact limsup_le_of_le (by isBoundedDefault) (h η hη)

/-- A lower limit which is at least `c - η` for all `η > 0`. -/
theorem le_liminf_rate {f : ℕ → EReal} {c : ℝ} (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ((c - η : ℝ) : EReal) ≤ f n) :
    (c : EReal) ≤ liminf f atTop := by
  have h1 : Tendsto (fun η : ℝ ↦ ((c - η : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (c : EReal)) := by
    have h2 : Continuous fun η : ℝ ↦ ((c - η : ℝ) : EReal) := continuous_coe_real_ereal.comp (by fun_prop)
    have h3 := h2.tendsto 0
    rw [sub_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact le_liminf_of_le (by isBoundedDefault) (h η hη)

/-- The event `b ≤ H⁻¹ log X` is null measurable. -/
theorem nullMeasurableSet_le_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P)
    {H b : ℝ} (hH : 0 < H) : NullMeasurableSet {ω | (b : EReal) ≤ ENNReal.log (X ω) * ((H⁻¹ : ℝ) : EReal)} P := by
  simp only [le_rate_iff hH]
  exact nullMeasurableSet_le aemeasurable_const hX

/-- Along a sequence with `γ_n → 0` and `H_n → ∞` the parameters are eventually in the range of the bounds. -/
theorem eventually_parameters {γs H : ℕ → ℝ} {Ns : ℕ → ℕ} (hN : ∀ n, 2 ≤ Ns n) (hγ : Tendsto γs atTop (𝓝 0))
    (hHe : ∀ n, H n = ((Ns n : ℝ) - 2) * γs n * Real.log 3) (hH : Tendsto H atTop atTop) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (H₀ : ℝ) : ∀ᶠ n in atTop, γs n ≤ γ₀ ∧ H₀ ≤ H n ∧ 0 < H n ∧ 4 ≤ Ns n := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  filter_upwards [hγ.eventually_le_const hγ₀, hγ.eventually_le_const one_pos, hH.eventually_ge_atTop H₀,
    hH.eventually_ge_atTop (2 * Real.log 3)] with n h1 h2 h3 h4
  refine ⟨h1, h3, lt_of_lt_of_le (by positivity) h4, ?_⟩
  have h5 : (0 : ℝ) ≤ (Ns n : ℝ) - 2 := sub_nonneg.2 (by exact_mod_cast hN n)
  have h6 : 2 * Real.log 3 ≤ ((Ns n : ℝ) - 2) * Real.log 3 := by
    rw [hHe] at h4
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg h5 hl3.le)
    linarith only [h4, this]
  have h7 := le_of_mul_le_mul_right h6 hl3
  exact_mod_cast (by linarith only [h7] : (4 : ℝ) ≤ Ns n)

end ScalarMultifractal.Thin.Rates
