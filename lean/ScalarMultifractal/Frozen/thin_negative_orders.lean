module

import ScalarMultifractal.Provider.thin_negative_orders
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Model.Core.Facts
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.partitionExponent
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.maxCellExponent
public import ScalarMultifractal.Frozen.Defs.sigmaOneLegendre
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty

/-! # `thin_negative_orders`

Source: *The multifractal structure*, `sections/02-results.tex:174-181`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Theorem 3.13 (negative orders and the smallest cells, `02-results.tex:174–181`). `μ = τ` or
`μ = μ_ξ`.
(a) For every `ε ∈ (0, 1)`, `γ₀` is an existential constant of the data and `ε`: for every
`γ ≤ γ₀`, every law and every energy measure, almost surely on `{μ(A_*) > 0}`,
`liminf_N s_N(μ, A_*) ≥ d + (1 − ε)γ`; for `μ = μ_ξ` and every `C₀ > 0`, with its own `γ₀` (data,
`C₀`), the same with `d + C₀γ`.
(b) For every `q < 0` and `ε > 0`, `γ₀` is an existential constant of the data, `q`, `ε`: for every
`γ ≤ γ₀`, every law and every energy measure, almost surely on `{μ_ξ(A_*) > 0}`,
`T̄(q; μ_ξ, A_*) ≤ T₀(q) + εγ`, and almost surely on `{τ(A_*) > 0}`,
`T̄(q; τ, A_*) ≤ d(q − 1) − γK_d(q) + εγ`; `d(q − 1) − γK_d(q)` equals `T₀(q)` for `−1/2 ≤ q < 0`
and is strictly larger for `q < −1/2`.
(c) There is `γ_A > 0` (the threshold of *The intermittent field*, Theorem 3.1, existential here:
data) such that for `γ ≤ γ_A`, if the law has the property (AN) or a Gaussian component, then
`μ(A_*) > 0` almost surely. -/
theorem thin_negative_orders (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let sN (ν : Measure (Vec d)) [IsFiniteMeasure ν]
        (hν : ν (closure (cube (0 : Vec d) 0))ᶜ = 0) : EReal :=
      liminf (fun k : ℕ ↦ maxCellExponent ν hν 0 (-2)
        (by
              have hz : latticePt (-2) (0 : Fin d → ℤ) = 0 := by
                funext i
                simp [latticePt, Pi.smul_apply]
              rw [hz]
              exact cube_sub_two_subset 0 0) (k + 2) (by omega) (by omega)) atTop
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) →
            ∃ hν : energyMeasureOf s (μ ω) hA (closure (cube (0 : Vec d) 0))ᶜ = 0,
              (((d : ℝ) + (1 - ε) * γ : ℝ) : EReal) ≤ sN (energyMeasureOf s (μ ω) hA) hν) ∧
    (∀ C0 : ℝ, 0 < C0 →
      ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          ∀ᵐ ω ∂M.P.toMeasure, 0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
            ∃ hν : slopeEnergyMeasure ξ (μ ω) (closure (cube (0 : Vec d) 0))ᶜ = 0,
              (((d : ℝ) + C0 * γ : ℝ) : EReal) ≤ sN (slopeEnergyMeasure ξ (μ ω)) hν) ∧
    (∀ q : ℝ, ∀ hq : q < 0, ∀ ε : ℝ, 0 < ε →
      ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
        let a : ℝ := 2 * γ / ((d : ℝ) + 2)
        let T0 : ℝ := d * (q - 1) - a * q * (q - 1)
        let Tbar : Measure (Vec d) → EReal := fun ν ↦
          limsup (fun k : ℕ ↦ partitionExponent ν q
            (cubeCells 0 (-2) (-((k : ℤ) + 2)) (by omega)) (k + 2) (by omega) hq.ne
            (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            ∀ᵐ ω ∂M.P.toMeasure, 0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
              Tbar (slopeEnergyMeasure ξ (μ ω)) ≤ ((T0 + ε * γ : ℝ) : EReal)) ∧
          (∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            0 < traceMeasure (μ ω) hA (cube 0 (-2)) →
            Tbar (traceMeasure (μ ω) hA) ≤
              ((d * (q - 1) - γ * sigmaOneLegendre (d := d) hd q + ε * γ : ℝ) : EReal)) ∧
          (-(1 / 2) ≤ q → d * (q - 1) - γ * sigmaOneLegendre (d := d) hd q = T0) ∧
          (q < -(1 / 2) → T0 < d * (q - 1) - γ * sigmaOneLegendre (d := d) hd q)) ∧
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) :=
  by exact ScalarMultifractal.Provider.thin_negative_orders d hd cstar hcstar κ hκ

end

end ScalarMultifractal
