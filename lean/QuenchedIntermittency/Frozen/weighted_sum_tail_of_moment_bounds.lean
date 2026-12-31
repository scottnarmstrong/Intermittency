module

import QuenchedIntermittency.Provider.weighted_sum_tail_of_moment_bounds
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-! # `weighted_sum_tail_of_moment_bounds`

Source: *Quenched intermittency*, `sections/04-window.tex:5-17`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace QuenchedIntermittency

/-- Lemma 6.1(a,b). Exponential moment and tail bounds for weighted sums of independent
nonnegative variables with finitely many controlled moments. -/
theorem weighted_sum_tail_of_moment_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ι → Ω → ℝ)
    (hZm : ∀ i, Measurable (Z i)) (hInd : iIndepFun Z P) (hZ : ∀ i ω, 0 ≤ Z i ω)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hW : Summable w)
    (σ : ℝ) (hσ : 0 < σ) (qmax : ℕ) (_hq : 2 ≤ qmax)
    (hmom : ∀ i (k : ℕ), 1 ≤ k → k ≤ qmax → eLpNorm (Z i) k P ≤ ENNReal.ofReal (k * σ)) :
    let W := ∑' i, w i
    let rate : ℝ := (2 * Real.exp 1 * σ)⁻¹
    ∀ T : ℝ, 0 < T →
      let m₀ : ℕ := ⌈2 * rate * T⌉₊
      m₀ ≤ qmax →
      let Y := fun i ω ↦ min (w i * Z i ω) T
      ((∀ i, Integrable (fun ω ↦ Real.exp (rate * Y i ω)) P ∧
          (∫ ω, Real.exp (rate * Y i ω) ∂P) ≤ 1 + w i) ∧
        ∀ t : ℝ, 0 < t →
          P {ω | ENNReal.ofReal t < ∑' i, ENNReal.ofReal (Y i ω)} ≤
            ENNReal.ofReal (Real.exp (-(rate * t) + W))) ∧
      (2 ≤ m₀ → 2 ≤ rate * T →
        P {ω | ENNReal.ofReal T < ∑' i, ENNReal.ofReal (w i * Z i ω)} ≤
          ENNReal.ofReal (Real.exp (-(rate * T) + W)) +
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m₀ * ∑' i, w i ^ m₀)) :=
  by exact QuenchedIntermittency.Provider.weighted_sum_tail_of_moment_bounds P Z hZm hInd hZ w hw hW σ hσ qmax _hq hmom

end QuenchedIntermittency
