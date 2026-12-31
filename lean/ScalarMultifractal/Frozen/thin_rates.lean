module

import ScalarMultifractal.Provider.thin_rates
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

/-! # `thin_rates`

Source: *The multifractal structure*, `sections/02-results.tex:186-192`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Theorem 3.14 (rates at every divergent height, `02-results.tex:186–193`). Let `0 < p = 2q < 1`. Along a sequence
of laws `M_n` with the same data, intensities `γ_n → 0`, energy measures `μ_n` and depths `N_n ≥ 2` (the domain of
`E_N`, `G_N`, `J_N`) with `H_n = (N_n − 2)γ_n log 3 → ∞`, and for `μ = τ` or `μ = μ_ξ` (fixed unit `ξ`): `G_N(p)`,
`J_N(p)`, `E_N(q)` are a.e. measurable with finite means on the tail;
`log G_N(p)/H → A_d(p)`, `log J_N(p)/H → A_d(p)`, `log E_N(q)/H → A_d(p) − q` in probability, and
also with the expectations taken before the logarithms (in `EReal`, `log 0 = −∞`);
`A_d(p) − q = 2q(q − 1)/(d + 2)`; and `(T_N(q; μ, A_*) − d(q − 1))/γ → q − A_d(p)` in probability, with null-measurable failure bands on the tail. -/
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
        Tendsto (fun n ↦ (Ms n).P.toMeasure (bad n)) atTop (𝓝 0) :=
  by exact ScalarMultifractal.Provider.thin_rates d hd cstar hcstar κ hκ

end

end ScalarMultifractal
