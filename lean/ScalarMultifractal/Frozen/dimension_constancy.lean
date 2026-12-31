module

import ScalarMultifractal.Provider.dimension_constancy
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf

/-! # `dimension_constancy`

Source: *The multifractal structure*, `sections/02-results.tex:212-219`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Theorem 3.16 (constancy of the dimensions, `02-results.tex:212–219`). `γ_A` is an existential constant of
the data. Let `γ ≤ γ_A`, let the law have a Gaussian component of strength `c_G > 0`, let `V ⊆ D` be a
nonempty open set and `μ = τ` or `μ = μ_ξ` (`ξ` fixed). (a) `ℙ[μ(V) > 0] ∈ {0, 1}` (the event is
null-measurable), and `μ(V) > 0` almost surely if `V = D` or `V ⊆ A_*`. (b) If `ℙ[μ(V) > 0] = 1`, four numbers
are almost surely the lower and upper Hausdorff and packing dimensions of `μ|_V`, and (c) if `V ∈ {D, A_*}`
the same four numbers, on the same event, are those of `τ|_V` (one quadruple). -/
theorem dimension_constancy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ cG : ℝ, 0 < cG → HasGaussianComponent M γ cG →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ V : Set (Vec d), IsOpen V → V.Nonempty → V ⊆ cube 0 0 →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        (NullMeasurableSet {ω | 0 < energyCellMass s (μ ω) V} M.P.toMeasure ∧
          (M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 0 ∨
            M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 1) ∧
          ((V = cube 0 0 ∨ V ⊆ cube 0 (-2)) →
            ∀ᵐ ω ∂M.P.toMeasure, 0 < energyCellMass s (μ ω) V)) ∧
        (M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 1 →
          ∃ a b c e : EReal, ∀ᵐ ω ∂M.P.toMeasure,
            ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
              ∀ t : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
                (t = s ∨ (t = none ∧ (V = cube 0 0 ∨ V = cube 0 (-2)))) →
                ∃ hne : (energyMeasureOf t (μ ω) hA).restrict V ≠ 0,
                  lowerDimH ((energyMeasureOf t (μ ω) hA).restrict V) hne = a ∧
                  upperDimH ((energyMeasureOf t (μ ω) hA).restrict V) hne = b ∧
                  lowerDimP ((energyMeasureOf t (μ ω) hA).restrict V) hne = c ∧
                  upperDimP ((energyMeasureOf t (μ ω) hA).restrict V) hne = e) :=
  by exact ScalarMultifractal.Provider.dimension_constancy d hd cstar hcstar

end

end ScalarMultifractal
