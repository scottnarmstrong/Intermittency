module

public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Tightness from a moment bound

A sequence of finite measures on a finite-dimensional normed space whose `p`-th moments
`∫ ‖x‖^p dμ N` are eventually bounded is tight (Markov's inequality). The convergence-in-law lemmas
of this folder use it to produce the tightness hypothesis from the moment bounds of the propagation
theorems. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A sequence of finite measures whose `p`-th moments (`p > 0`) are eventually bounded by a
constant is tight. -/
theorem cvlaw_isTight_of_moment {μ : ℕ → Measure E} [∀ N, IsFiniteMeasure (μ N)] {p : ℝ}
    (hp : 0 < p) (C : ℝ)
    (h : ∀ᶠ N in atTop, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂μ N ≤ ENNReal.ofReal C) :
    IsTightMeasureSet (Set.range μ) := by
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ (-p))) atTop (𝓝 0) := by
    have : Tendsto (fun r : ℝ ↦ C * r ^ (-p)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hp).const_mul C
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun r ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h] with N hN
  have hr' : 0 < r ^ p := Real.rpow_pos_of_pos hr p
  have hmark := mul_meas_ge_le_lintegral₀ (μ := μ N)
    (f := fun x ↦ ENNReal.ofReal (‖x‖ ^ p))
    (ENNReal.measurable_ofReal.comp ((measurable_norm (α := E)).pow_const p)).aemeasurable
    (ENNReal.ofReal (r ^ p))
  have hsub : μ N {x | r < ‖x‖} ≤ μ N {x | ENNReal.ofReal (r ^ p) ≤ ENNReal.ofReal (‖x‖ ^ p)} :=
    measure_mono fun x hx ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow hr.le (le_of_lt hx) hp.le)
  have h1 : ENNReal.ofReal (r ^ p) * μ N {x | r < ‖x‖} ≤ ENNReal.ofReal C :=
    (mul_le_mul_right hsub _).trans (hmark.trans hN)
  have h2 : μ N {x | r < ‖x‖} ≤ ENNReal.ofReal C / ENNReal.ofReal (r ^ p) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hr')) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact h1
  refine h2.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos hr', Real.rpow_neg hr.le, div_eq_mul_inv]
