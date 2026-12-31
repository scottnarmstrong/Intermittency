module

import ScalarMultifractal.Provider.thin_levels_parabola
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.cube_isDomain
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.packingDim
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.lowerOscExponent
public import ScalarMultifractal.Frozen.Defs.upperOscExponent

/-! # `thin_levels_parabola`

Source: *The multifractal structure*, `sections/02-results.tex:154-160`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Theorem 3.11 (the parabola of exact levels, `02-results.tex:156–162`). For every `K ≥ 0` and
`ε > 0`, `γ₀` is an existential constant of the data, `K`, `ε`. For every `γ ≤ γ₀`, every law, every
energy measure and `μ = τ` or `μ = μ_ξ` (fixed unit `ξ`): almost surely on `{μ(A_*) > 0}`, for every
`α ∈ [d − (1 + K)a, d + a]`, `|dim_H E_μ(α; A_*) − F₀(α)| ≤ εγ` and
`|dim_P E_μ(α; A_*) − F₀(α)| ≤ εγ` (each as two inequalities in `EReal`). If `μ = μ_ξ`, the same
holds, almost surely on `{μ_ξ(A_*) > 0}`, for `{x ∈ A_* : H^-_ξ(x) = H^+_ξ(x) = g(α)}` (both
dimensions) and, for `dim_H`, for `{x ∈ A_* : H^-_ξ(x) = g(α)}`. -/
theorem thin_levels_parabola (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ K : ℝ, 0 ≤ K → ∀ ε : ℝ, 0 < ε →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let a : ℝ := 2 * γ / ((d : ℝ) + 2)
      let F0 : ℝ → ℝ := fun α ↦ d - (d + a - α) ^ 2 / (4 * a)
      let g : ℝ → ℝ := fun t ↦ 1 - γ / 2 + (t - d) / 2
      let near : EReal → ℝ → Prop := fun D x ↦
        ((x - ε * γ : ℝ) : EReal) ≤ D ∧ D ≤ ((x + ε * γ : ℝ) : EReal)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        (∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) →
            ∀ α ∈ Set.Icc ((d : ℝ) - (1 + K) * a) (d + a),
              near (hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) α (cube 0 (-2))
                (cube_isDomain 0 (-2)).1)) (F0 α) ∧
              near (packingDim (exactLevelSet (energyMeasureOf s (μ ω) hA) α (cube 0 (-2))
                (cube_isDomain 0 (-2)).1)) (F0 α)) ∧
        ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1), ∀ᵐ ω ∂M.P.toMeasure,
          0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
          ∀ α ∈ Set.Icc ((d : ℝ) - (1 + K) * a) (d + a),
            near (hausdorffDim {x | ∃ hx : x ∈ cube (0 : Vec d) 0, x ∈ cube (0 : Vec d) (-2) ∧
              lowerOscExponent ξ hξ ω x hx = (g α : EReal) ∧
              upperOscExponent ξ hξ ω x hx = (g α : EReal)}) (F0 α) ∧
            near (packingDim {x | ∃ hx : x ∈ cube (0 : Vec d) 0, x ∈ cube (0 : Vec d) (-2) ∧
              lowerOscExponent ξ hξ ω x hx = (g α : EReal) ∧
              upperOscExponent ξ hξ ω x hx = (g α : EReal)}) (F0 α) ∧
            near (hausdorffDim {x | ∃ hx : x ∈ cube (0 : Vec d) 0, x ∈ cube (0 : Vec d) (-2) ∧
              lowerOscExponent ξ hξ ω x hx = (g α : EReal)}) (F0 α) :=
  by exact ScalarMultifractal.Provider.thin_levels_parabola d hd cstar hcstar κ hκ

end

end ScalarMultifractal
