module

import IntermittentField.Provider.dimension_energyMeasure
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidStructureFn

/-! # `dimension_energyMeasure`

Source: *The intermittent field*, `sections/01-statements.tex:221-270`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.4(f): for an energy measure `M_γ` and `ξ₄` the limit of (b) at `p = 4`, with
`δ = d + 2γ − ξ_4`: `δ ≥ d − 4γ/(d+2) − Cγ/h`, and almost surely the measure `μ_tr`, the restriction
to `Ā_*` of `tr M_γ` (written as the total variation of the signed measure `tr M_γ`, which is
`tr M_γ` itself since `M_γ ≥ 0` almost surely), has no atoms, finite `α`-energy
`∬ |x − y|^{−α} dμ_tr dμ_tr` (Euclidean `|·|`) for every `α ∈ (0, δ)`, and every Borel set of
positive `μ_tr`-measure has Hausdorff dimension at least `δ`. -/
theorem dimension_energyMeasure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let pstar : ℝ := crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ ξ₄ : ℝ, Tendsto (fun k : ℕ ↦
        Real.logb 3 (inviscidStructureFn M e' 4 (k + 2) (by omega)).toReal / ((k : ℝ) + 2))
          atTop (𝓝 ξ₄) →
      let δ : ℝ := d + 2 * γ - ξ₄
      d - 4 * γ / (d + 2) - C * γ / blockLength κ γ ≤ δ ∧
      ∀ᵐ ω ∂M.P.toMeasure,
        let τ : Measure (Vec d) := (SignedMeasure.totalVariation ((μ ω).mapRange
          (Matrix.traceAddMonoidHom (Fin d) ℝ) continuous_id.matrix_trace)).restrict
            (closure (cube 0 (-2)))
        (∀ x : Vec d, τ {x} = 0) ∧
        (∀ α : ℝ, 0 < α → α < δ →
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ∂τ ∂τ < ⊤) ∧
        ∀ E : Set (Vec d), MeasurableSet E → 0 < τ E → ENNReal.ofReal δ ≤ dimH E :=
  by exact IntermittentField.Provider.dimension_energyMeasure d hd cstar hcstar κ hκ

end

end IntermittentField
