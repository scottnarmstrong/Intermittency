module

import ScalarMultifractal.Provider.thin_envelope
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MatrixChaos.Frozen.Defs.partitionExponent
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import ScalarMultifractal.Frozen.Defs.cellGradientAvg
public import ScalarMultifractal.Frozen.Defs.cellIncrementAvg
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty

/-! # `thin_envelope`

Source: *The multifractal structure*, `sections/02-results.tex:163-169`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Theorem 3.12 (envelopes on `(0, 1/2]`, `02-results.tex:164–170`). For every `ε > 0`, `γ₀` is an
existential constant of the data and `ε`. For every `γ ≤ γ₀`, every law, every energy measure and
`μ = τ` or `μ = μ_ξ` (fixed unit `ξ`):
* almost surely on `{μ(A_*) > 0}`, for all `q ∈ (0, 1/2]` at once,
  `T₀(q) − εγ ≤ T̲(q; μ, A_*) ≤ T̄(q; μ, A_*) ≤ T₀(q) + εγ`;
* for `q ∈ (0, 1/2]`, `X_N = ∑_{Q ∈ 𝒞_{−N}(A_*)} μ(Q)^q` is a.e. measurable and the lower and upper
  limits of `−N⁻¹ log₃ 𝔼 X_N` (that is, `−upperLogRate` and `−lowerLogRate` of `𝔼 X_N`) lie in
  `[T₀(q) − εγ, T₀(q) + εγ]`;
* for each `p = 2q ∈ (0, 1]`, almost surely on `{μ(A_*) > 0}`, the lower and upper limits of
  `N⁻¹ log₃ G_N(p)` and of `N⁻¹ log₃ J_N(p)` lie in `[γA_d(p) − εγ, γA_d(p) + εγ]`;
* `G_N(p)`, `J_N(p)` are a.e. measurable and the same interval contains the lower and upper limits of
  `N⁻¹ log₃ 𝔼 G_N(p)` and `N⁻¹ log₃ 𝔼 J_N(p)`. -/
theorem thin_envelope (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ ε : ℝ, 0 < ε →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let a : ℝ := 2 * γ / ((d : ℝ) + 2)
      let T0 : ℝ → ℝ := fun q ↦ d * (q - 1) - a * q * (q - 1)
      let band : ℝ → EReal → EReal → Prop := fun x lo hi ↦
        ((x - ε * γ : ℝ) : EReal) ≤ lo ∧ hi ≤ ((x + ε * γ : ℝ) : EReal)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        (∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) →
          ∀ q : ℝ, ∀ hq : q ∈ Set.Ioc 0 (1 / 2),
            let PE : ℕ → EReal := fun k ↦ partitionExponent (energyMeasureOf s (μ ω) hA) q
              (cubeCells 0 (-2) (-((k : ℤ) + 2)) (by omega)) (k + 2) (by omega) hq.1.ne'
              (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)
            ((T0 q - ε * γ : ℝ) : EReal) ≤ liminf PE atTop ∧
            liminf PE atTop ≤ limsup PE atTop ∧
            limsup PE atTop ≤ ((T0 q + ε * γ : ℝ) : EReal)) ∧
        (∀ q ∈ Set.Ioc (0 : ℝ) (1 / 2),
          let X : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦
            ∑ Q ∈ cubeCells (d := d) 0 (-2) (-((k : ℤ) + 2)) (by omega),
              energyCellMass s (μ ω) Q ^ q
          (∀ k, AEMeasurable (X k) M.P.toMeasure ∧ (∫⁻ ω, X k ω ∂M.P.toMeasure) < ⊤) ∧
          band (T0 q) (-upperLogRate fun k ↦ ∫⁻ ω, X k ω ∂M.P.toMeasure)
            (-lowerLogRate fun k ↦ ∫⁻ ω, X k ω ∂M.P.toMeasure)) ∧
        ∀ p : ℝ, ∀ hp : 0 < p, p ≤ 1 →
          let G : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦
            cellGradientAvg s p hp ((k : ℤ) + 2) (by omega) ω
          let J : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦
            cellIncrementAvg s p hp ((k : ℤ) + 2) (by omega) ω
          (∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) →
            band (γ * growthExponent d p) (lowerLogRate fun k ↦ G k ω)
              (upperLogRate fun k ↦ G k ω) ∧
            band (γ * growthExponent d p) (lowerLogRate fun k ↦ J k ω)
              (upperLogRate fun k ↦ J k ω)) ∧
          (∀ k, AEMeasurable (G k) M.P.toMeasure ∧ AEMeasurable (J k) M.P.toMeasure ∧
            (∫⁻ ω, G k ω ∂M.P.toMeasure) < ⊤ ∧ (∫⁻ ω, J k ω ∂M.P.toMeasure) < ⊤) ∧
          band (γ * growthExponent d p) (lowerLogRate fun k ↦ ∫⁻ ω, G k ω ∂M.P.toMeasure)
            (upperLogRate fun k ↦ ∫⁻ ω, G k ω ∂M.P.toMeasure) ∧
          band (γ * growthExponent d p) (lowerLogRate fun k ↦ ∫⁻ ω, J k ω ∂M.P.toMeasure)
            (upperLogRate fun k ↦ ∫⁻ ω, J k ω ∂M.P.toMeasure) :=
  by exact ScalarMultifractal.Provider.thin_envelope d hd cstar hcstar κ hκ

end

end ScalarMultifractal
