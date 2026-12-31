module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.packingDim
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
import ScalarMultifractal.Levels.Sets.Band
import ScalarMultifractal.Levels.Sets.Cumulative

/-! # The quadratic band (Corollary 3.8)

Source: `sections/02-results.tex:112-114`; proof `sections/07-levels.tex:140-164`. The trees of cells and the covering
bounds are in `Levels/Sets/`; the children of the cells come from Proposition 7.5 (`Levels/OneParent/`). -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

/-- Corollary 3.8 (the quadratic band, `02-results.tex:112–114`). For every compact `K ⊂ (−∞, 1)`, `γ₁` and `C` are
existential constants of the data and `K`. For every `γ ≤ γ₁` and every law, almost surely, for each `V ∈ {D, A_*}`,
every `μ ∈ {τ} ∪ {μ_ξ}` with `μ(V) > 0` and every `t = d − a + ka`, `k ∈ K`: `dim_H E_μ(t; V) = dim_P E_μ(t; V)` and
`|dim_H E_μ(t; V) − F₀(t)| ≤ Cγ/h` (written as the two inequalities in `EReal`, which make `dim_H E_μ(t; V)` finite). -/
theorem levels_quadratic_band (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Iio 1 →
    ∃ γ1 C : ℝ, 0 < γ1 ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      let h : ℝ := blockLength κ γ
      let a : ℝ := 2 * γ / (d + 2)
      let F0 : ℝ → ℝ := fun α ↦ d - (d + a - α) ^ 2 / (4 * a)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        ∀ (V : Set (Vec d)) (hV : IsOpen V), (V = cube 0 0 ∨ V = cube 0 (-2)) →
          0 < energyMeasureOf s (μ ω) hA V → ∀ k ∈ K,
            let t : ℝ := d - a + k * a
            hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) =
              packingDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) ∧
            ((F0 t - C * γ / h : ℝ) : EReal) ≤
              hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) ∧
            hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) ≤
              ((F0 t + C * γ / h : ℝ) : EReal) :=
  Levels.Sets.levels_quadratic_band_of_oneParent d hd cstar hcstar κ hκ (Levels.Sets.eventually_hasChildren d hd cstar hcstar κ hκ)

end ScalarMultifractal.Provider
