module

import ScalarMultifractal.Provider.one_local_dimension
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Probability.Moments.Variance
public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import ScalarMultifractal.Frozen.Defs.addressCell
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf

/-! # `one_local_dimension`

Source: *The multifractal structure*, `sections/02-results.tex:295-308`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Theorem 3.22 (one local dimension, `02-results.tex:295–308`). `γ_one` is an existential constant of the
data. For `γ ≤ γ_one` and every law there is `D₀` (law, `γ`) such that: (a) almost surely, for `μ = τ` and
every `μ = μ_ξ`, `μ(D) > 0`, `dim_loc(μ, x) = Dim_loc(μ, x) = D₀` for `μ`-a.e. `x ∈ D̄`, and for every open
`V ⊆ D` with `μ(V) > 0`, `μ|_V` is exact dimensional of dimension `D₀` with its four dimensions equal to `D₀`;
(b) on the same event, for every such `μ` and `V`, `P = μ|_V/μ(V)` satisfies
`n⁻² Var_{x∼P}(log P(Q_n(x))) → 0`, with `log P(Q_n(x))` on the full-mass union of the open cells (the
variable square integrable). -/
theorem one_local_dimension (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γone : ℝ, 0 < γone ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γone →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ D0 : ℝ,
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          0 < energyMeasureOf s (μ ω) hA (cube 0 0) ∧
          (∀ᵐ x ∂energyMeasureOf s (μ ω) hA, x ∈ closure (cube 0 0) →
            lowerLocalDim (energyMeasureOf s (μ ω) hA) x = D0 ∧
            upperLocalDim (energyMeasureOf s (μ ω) hA) x = D0) ∧
          ∀ V : Set (Vec d), IsOpen V → V ⊆ cube 0 0 → 0 < energyMeasureOf s (μ ω) hA V →
            IsExactDimensional ((energyMeasureOf s (μ ω) hA).restrict V) D0 ∧
            (∃ hne : (energyMeasureOf s (μ ω) hA).restrict V ≠ 0,
              lowerDimH ((energyMeasureOf s (μ ω) hA).restrict V) hne = D0 ∧
              upperDimH ((energyMeasureOf s (μ ω) hA).restrict V) hne = D0 ∧
              lowerDimP ((energyMeasureOf s (μ ω) hA).restrict V) hne = D0 ∧
              upperDimP ((energyMeasureOf s (μ ω) hA).restrict V) hne = D0) ∧
            let P : Measure (Vec d) := (energyMeasureOf s (μ ω) hA V)⁻¹ •
              (energyMeasureOf s (μ ω) hA).restrict V
            let G : ℕ → Set (Vec d) := fun n ↦ {x | ∃ z : Fin d → ℤ,
              x ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ))}
            let X : ℕ → Vec d → ℝ := fun n x ↦
              @dite ℝ (x ∈ G n) (Classical.propDecidable _)
                (fun hx ↦ Real.log (P (addressCell n ⟨x, hx⟩)).toReal) (fun _ ↦ 0)
            (∀ n, P (G n)ᶜ = 0) ∧ (∀ n, MemLp (X n) 2 P) ∧
            Tendsto (fun n : ℕ ↦ variance (X n) P / ((n : ℝ) ^ 2)) atTop (𝓝 0) :=
  by exact ScalarMultifractal.Provider.one_local_dimension d hd cstar hcstar κ hκ

end

end ScalarMultifractal
