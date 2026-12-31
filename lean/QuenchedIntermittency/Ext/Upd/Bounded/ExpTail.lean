module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Exp
import AnomalousScaling.Prelim.Count.ExcessMoment

/-! # Exponential moment from a tail above a threshold

This replaces the integrations by parts in the proof of Theorem 3.11
(`sections/10-bounded.tex:128-150`). -/

public section

open MeasureTheory AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- Two exponential terms whose rates are at least `z`. -/
theorem two_exp_neg_le {C x y z : ℝ} (hC : 0 ≤ C) (hx : z ≤ x) (hy : z ≤ y) :
    C * Real.exp (-x) + C * Real.exp (-y) ≤ 2 * C * Real.exp (-z) := by
  calc
    _ ≤ C * Real.exp (-z) + C * Real.exp (-z) := by gcongr
    _ = _ := by ring

/-- If `P[Y > t] ≤ A e^{-2t}` for `t ≥ T ≥ 0`, then `E e^Y ≤ (1 + A) e^T`. -/
theorem lintegral_exp_le_of_tail_above {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (htail : ∀ t : ℝ, T ≤ t → μ {ω | t < Y ω} ≤ ENNReal.ofReal (A * Real.exp (-(2 * t)))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω)) ∂μ ≤ ENNReal.ofReal ((1 + A) * Real.exp T) := by
  let X (ω : Ω) := ENNReal.ofReal (Y ω - T)
  have hX : Measurable X := (hY.sub_const T).ennreal_ofReal
  have h := ((pre_count_exponential_moment (μ := μ) hX (A := A) (τ := 1 / 2) hA (by norm_num)
    (fun t ht ↦ by
      have hs : {ω | ENNReal.ofReal t < X ω} ⊆ {ω | T + t < Y ω} := fun ω hω ↦ by
        have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).1 hω
        change T + t < Y ω
        linarith
      refine (measure_mono hs).trans ((htail (T + t) (by linarith)).trans ?_)
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)
      linarith)).2 1 zero_le_one (by norm_num))
  have hpt (ω : Ω) : Real.exp (Y ω) ≤ Real.exp T * Real.exp (1 * (X ω).toReal) := by
    rw [← Real.exp_add, one_mul, ENNReal.toReal_ofReal']
    exact Real.exp_le_exp.2 (by linarith [le_max_left (Y ω - T) 0])
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp T) * ENNReal.ofReal (Real.exp (1 * (X ω).toReal)) ∂μ :=
      lintegral_mono fun ω ↦ (ENNReal.ofReal_le_ofReal (hpt ω)).trans_eq
        (ENNReal.ofReal_mul (Real.exp_pos _).le)
    _ = ENNReal.ofReal (Real.exp T) *
        ENNReal.ofReal (∫ ω, Real.exp (1 * (X ω).toReal) ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ofReal_integral_eq_lintegral_ofReal h.1
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    _ ≤ ENNReal.ofReal (Real.exp T) * ENNReal.ofReal (1 + A) := by
      gcongr
      linarith [h.2]
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

end QuenchedIntermittency
