module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MatrixChaos.Frozen.Defs.partitionExponent
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.cellGradientAvg
public import ScalarMultifractal.Frozen.Defs.cellIncrementAvg
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Thin.Rates.Assembly
import ScalarMultifractal.Thin.Rates.Logs
import ScalarMultifractal.Thin.Rates.LowerLimit
import ScalarMultifractal.Thin.Rates.MeanLimit

/-! # Rates at every divergent height (Theorem 3.14)

Source: `sections/02-results.tex:186-192`, proof in `sections/09-thin.tex`. The upper bounds for the means
(`thin_rates_upper_mean`) and the lower bounds in probability (`thin_rates_lower`) are proved in `Thin/Rates/`; here they
are combined by Markov's inequality and rewritten for the partition exponent. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal NNReal
open ScalarMultifractal.Thin.Rates

namespace ScalarMultifractal.Provider

/-- Theorem 3.14 (rates at every divergent height), in the form. -/
theorem thin_rates (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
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
      ∀ q : ℝ, ∀ hq : 0 < q, 2 * q < 1 →
        let A : ℝ := growthExponent d (2 * q)
        let rate : ℕ → ℝ≥0∞ → EReal := fun n x ↦ ENNReal.log x * (((H n)⁻¹ : ℝ) : EReal)
        let inProb : (ℕ → (ℤ → ShellField d) → ℝ≥0∞) → ℝ → Prop := fun X c ↦
          ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ (Ms n).P.toMeasure {ω | ¬ (
            ((c - η : ℝ) : EReal) ≤ rate n (X n ω) ∧ rate n (X n ω) ≤ ((c + η : ℝ) : EReal))})
            atTop (𝓝 0)
        let G : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun n ω ↦
          cellGradientAvg s (2 * q) (by positivity) (Ns n) (by exact_mod_cast hN n) ω
        let J : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun n ω ↦
          cellIncrementAvg s (2 * q) (by positivity) (Ns n) (by exact_mod_cast hN n) ω
        let E : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun n ω ↦
          cellDensityAvg (energyCellMass s (μs n ω)) q hq 0 (-2) (-(Ns n : ℤ))
            (by have := hN n; omega)
        (∀ᶠ n in atTop, AEMeasurable (G n) (Ms n).P.toMeasure ∧ AEMeasurable (J n) (Ms n).P.toMeasure ∧
          AEMeasurable (E n) (Ms n).P.toMeasure ∧
          (∫⁻ ω, G n ω ∂(Ms n).P.toMeasure) < ⊤ ∧ (∫⁻ ω, J n ω ∂(Ms n).P.toMeasure) < ⊤ ∧
          (∫⁻ ω, E n ω ∂(Ms n).P.toMeasure) < ⊤) ∧
        inProb G A ∧ inProb J A ∧ inProb E (A - q) ∧
        Tendsto (fun n ↦ rate n (∫⁻ ω, G n ω ∂(Ms n).P.toMeasure)) atTop (𝓝 (A : EReal)) ∧
        Tendsto (fun n ↦ rate n (∫⁻ ω, J n ω ∂(Ms n).P.toMeasure)) atTop (𝓝 (A : EReal)) ∧
        Tendsto (fun n ↦ rate n (∫⁻ ω, E n ω ∂(Ms n).P.toMeasure)) atTop
          (𝓝 ((A - q : ℝ) : EReal)) ∧
        A - q = 2 * q * (q - 1) / ((d : ℝ) + 2) ∧
        ∀ η : ℝ, 0 < η →
        let bad : ℕ → Set (ℤ → ShellField d) := fun n ↦ {ω | ¬ ∃ hA : ∀ E, MeasurableSet E →
            (μs n ω E).PosSemidef,
          ((q - A - η : ℝ) : EReal) ≤
            (partitionExponent (energyMeasureOf s (μs n ω) hA) q
                (cubeCells 0 (-2) (-(Ns n : ℤ)) (by have := hN n; omega)) (Ns n)
                (by have := hN n; omega) hq.ne' (cubeCells_nonempty _ _ _ _)
                (cubeCells_measurableSet _ _ _ _) - ((d * (q - 1) : ℝ) : EReal)) *
              (((γs n)⁻¹ : ℝ) : EReal) ∧
          (partitionExponent (energyMeasureOf s (μs n ω) hA) q
                (cubeCells 0 (-2) (-(Ns n : ℤ)) (by have := hN n; omega)) (Ns n)
                (by have := hN n; omega) hq.ne' (cubeCells_nonempty _ _ _ _)
                (cubeCells_measurableSet _ _ _ _) - ((d * (q - 1) : ℝ) : EReal)) *
              (((γs n)⁻¹ : ℝ) : EReal) ≤ ((q - A + η : ℝ) : EReal)}
        (∀ᶠ n in atTop, NullMeasurableSet (bad n) (Ms n).P.toMeasure) ∧
        Tendsto (fun n ↦ (Ms n).P.toMeasure (bad n)) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  intro γs Ms Ns μs hN hγ hM hR hμ hγ0 H hH s q hq hq1 A rate inProb G J E
  obtain ⟨hU₁, hU₂⟩ := thin_rates_upper_mean d hd cstar hcstar κ hκ γs Ms Ns μs hN hγ hM hR hμ hγ0 hH s
  obtain ⟨hEm, hEr⟩ := hU₁ q hq (by linarith only [hq, hq1])
  obtain ⟨hGJ, hGr, hJr⟩ := hU₂ (2 * q) (by positivity) hq1
  have hL (v0 : ℝ) (hv0 : 0 < v0) :=
    (thin_rates_lower d hd cstar hcstar κ hκ γs Ms Ns μs hN hγ hM hR hμ hγ0 hH s q hq hq1 v0 hv0).2
  have hsq {a : ℕ → ℝ≥0∞} {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0)) (hab : ∀ n, a n ≤ b n) :
      Tendsto a atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le) hab
  obtain ⟨hG₁, hG₂⟩ := tendsto_of_bounds (X := G) hH (hGJ.mono fun n h ↦ h.1) hGr fun η hη ↦
    hsq (hL η hη) fun n ↦ measure_mono fun ω hω hgood ↦ hω hgood.2.1
  obtain ⟨hJ₁, hJ₂⟩ := tendsto_of_bounds (X := J) hH (hGJ.mono fun n h ↦ h.2.1) hJr fun η hη ↦
    hsq (hL η hη) fun n ↦ measure_mono fun ω hω hgood ↦ hω hgood.2.2
  obtain ⟨hE₁, hE₂⟩ := tendsto_of_bounds (X := E) hH (hEm.mono fun n h ↦ h.1) hEr fun η hη ↦
    hsq (hL η hη) fun n ↦ measure_mono fun ω hω hgood ↦ hω hgood.1
  refine ⟨?_, hG₁, hJ₁, hE₁, hG₂, hJ₂, hE₂, ?_, fun η hη ↦ ?_⟩
  · filter_upwards [hEm, hGJ] with n h1 h2
    exact ⟨h2.1, h2.2.1, h1.1, h2.2.2.1, h2.2.2.2, h1.2⟩
  · simp only [A, growthExponent]
    field_simp
    ring
  intro bad
  obtain ⟨γ₁, hγ₁, hF⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  -- almost surely the event is an event for `E_N(q)`
  have hbad : ∀ᶠ n in atTop, bad n =ᵐ[(Ms n).P.toMeasure] {ω | ¬ (
      ((q - A - η : ℝ) : EReal) ≤ partRate d q (Ns n) (γs n) (E n ω) ∧
      partRate d q (Ns n) (γs n) (E n ω) ≤ ((q - A + η : ℝ) : EReal))} := by
    filter_upwards [hγ0.eventually_le_const hγ₁] with n hn
    filter_upwards [hF _ (hγ n) hn (Ms n) (hM n) (hR n) _ (hμ n)] with ω ⟨hA, _⟩
    have e := partitionExponent_eq_partRate (energyMeasureOf s (μs n ω) hA) hq (N := Ns n)
      (by have := hN n; omega) (by have := hN n; omega) (γs n)
    rw [Cells.cellDensityAvg_energyMeasureOf s hA] at e
    refine propext (not_congr ⟨fun ⟨hA', h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨hA, ?_, ?_⟩⟩)
    · rw [e] at h1 h2
      exact ⟨h1, h2⟩
    · rw [e]
      exact h1
    · rw [e]
      exact h2
  constructor
  · filter_upwards [hbad, hEm] with n hn h1
    have h2 := (measurable_partRate d q (Ns n) (hγ n)).comp_aemeasurable h1.1
    exact ((nullMeasurableSet_le aemeasurable_const h2).inter
      (nullMeasurableSet_le h2 aemeasurable_const)).compl.congr hn.symm
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hE₁ (η / 2) (half_pos hη))
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hbad, eventually_parameters hN hγ0 (fun _ ↦ rfl) hH one_pos
      (4 * (d + |A - q|) * Real.log 3 / η)] with n hn ⟨h1, h2, h3, _⟩
    rw [measure_congr hn]
    refine measure_mono fun ω hω hgood ↦ hω ?_
    have h := partRate_bounds (d := d) (q := q) (hN n) (hγ n) h1 hη rfl h3 h2 hgood.1 hgood.2
    rwa [neg_sub] at h

end ScalarMultifractal.Provider
