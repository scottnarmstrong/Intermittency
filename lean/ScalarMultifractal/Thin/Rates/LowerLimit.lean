module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.cellGradientAvg
public import ScalarMultifractal.Frozen.Defs.cellIncrementAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import ScalarMultifractal.Points.Similarity.Validity
import ScalarMultifractal.Pressure.Energy.Average
import ScalarMultifractal.Thin.Rates.Logs
import ScalarMultifractal.Thin.Rates.LowerRate

/-! # The three averages are large with probability tending to one (Theorem 3.14, Step 3)

Source: `sections/09-thin.tex`, proof of Theorem 3.14, Step 3 (`09-thin.tex:220`). The bounds of `LowerRate` with
probability at least `1 - u₀`, for every `u₀ > 0`, along the sequences with `γ_n → 0` and `H_n → ∞`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

open Thin.Rates

/-- Step 3 of the proof of Theorem 3.14 (`09-thin.tex:220`), with the conclusion Step 4 draws from it: along the
sequences of `thin_rates_upper_mean`, for `0 < p = 2q < 1` and every `v₀ > 0`, the probability that
`H⁻¹ log E_N(q) ≥ A_d(p) − q − v₀`, `H⁻¹ log G_N(p) ≥ A_d(p) − v₀` and `H⁻¹ log J_N(p) ≥ A_d(p) − v₀` fail tends to
zero (the source: with probability at least `1 − u₀` for all late terms, `u₀` arbitrary). -/
theorem thin_rates_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (γs : ℕ → ℝ) (Ms : ℕ → ABKModel d) (Ns : ℕ → ℕ)
      (μs : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (hN : ∀ n, 2 ≤ Ns n),
      (∀ n, 0 < γs n) → (∀ n, IsShellModel (Ms n) (γs n) cstar) →
      (∀ n, IsRotationInvariant (Ms n)) → (∀ n, IsEnergyMeasure (Ms n) 0 (μs n)) →
      Tendsto γs atTop (𝓝 0) →
      let H : ℕ → ℝ := fun n ↦ ((Ns n : ℝ) - 2) * γs n * Real.log 3
      Tendsto H atTop atTop →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
      ∀ q : ℝ, ∀ hq : 0 < q, 2 * q < 1 → ∀ v0 : ℝ, 0 < v0 →
        let A : ℝ := growthExponent d (2 * q)
        let rate : ℕ → ℝ≥0∞ → EReal := fun n x ↦ ENNReal.log x * (((H n)⁻¹ : ℝ) : EReal)
        let bad : ℕ → Set (ℤ → ShellField d) := fun n ↦ {ω | ¬ (
            ((A - q - v0 : ℝ) : EReal) ≤ rate n (cellDensityAvg (energyCellMass s (μs n ω)) q hq
              0 (-2) (-(Ns n : ℤ)) (by have := hN n; omega)) ∧
            ((A - v0 : ℝ) : EReal) ≤
              rate n (cellGradientAvg s (2 * q) (by positivity) (Ns n) (by exact_mod_cast hN n) ω) ∧
            ((A - v0 : ℝ) : EReal) ≤
              rate n (cellIncrementAvg s (2 * q) (by positivity) (Ns n) (by exact_mod_cast hN n) ω))}
        (∀ᶠ n in atTop, NullMeasurableSet (bad n) (Ms n).P.toMeasure) ∧
        Tendsto (fun n ↦ (Ms n).P.toMeasure (bad n)) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  -- the bounds do not depend on `κ`
  have _ := hκ
  intro γs Ms Ns μs hN hγ hM hR hμ hγ0 H hH s q hq hq1 v0 hv0 A rate bad
  constructor
  · obtain ⟨_, γ₁, -, hγ₁, hm⟩ := Points.exists_averages_valid d hd cstar hcstar
    filter_upwards [eventually_parameters hN hγ0 (fun _ ↦ rfl) hH hγ₁ 0] with n ⟨h1, _, h3, _⟩
    obtain ⟨hG, hJ⟩ := (hm _ (hγ n) h1 (Ms n) (hM n) (hR n) s (2 * q) (by positivity) hq1.le).1 (Ns n)
      (by exact_mod_cast hN n)
    have hE := (Pressure.Energy.lintegral_cellDensityAvg (hμ n).2.1 (Ms n).P.toMeasure s hq (-(Ns n : ℤ))
      (by have := hN n; omega)).1.aemeasurable (μ := (Ms n).P.toMeasure)
    exact ((nullMeasurableSet_le_rate hE h3).inter
      ((nullMeasurableSet_le_rate hG h3).inter (nullMeasurableSet_le_rate hJ h3))).compl
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨u₀, hu₀, hu₀ε⟩ : ∃ u₀ : ℝ, 0 < u₀ ∧ ENNReal.ofReal u₀ ≤ ε := by
      obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨r, ENNReal.ofReal_pos.1 hr.1, hr.2.le⟩
    obtain ⟨γ₀, H₀, hγ₀, h⟩ := exists_lower_rates d hd cstar hcstar s hq hq1 hv0 hu₀
    filter_upwards [eventually_parameters hN hγ0 (fun _ ↦ rfl) hH hγ₀ H₀] with n ⟨h1, h2, h3, _⟩
    refine le_trans (measure_mono fun ω hω ↦ ?_) ((h _ (Ms n) (hγ n) h1 (hM n) (hR n) _ (hμ n) (Ns n)
      (by exact_mod_cast hN n) (by have := hN n; omega) (by positivity) h2).trans hu₀ε)
    exact fun hgood ↦ hω ⟨(le_rate_iff h3).2 hgood.1, (le_rate_iff h3).2 hgood.2.1, (le_rate_iff h3).2 hgood.2.2⟩

end

end ScalarMultifractal
