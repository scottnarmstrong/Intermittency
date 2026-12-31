module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.packingDim
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
import ScalarMultifractal.Levels.Sets.Band
import ScalarMultifractal.Levels.Sets.Cumulative

/-! # Level sets at every supergradient (Theorem 3.7)

Source: `sections/02-results.tex:97-107`; proof `sections/07-levels.tex:140-164`. The trees of cells and the covering
bounds are in `Levels/Sets/`; the children of the cells come from Proposition 7.5 (`Levels/OneParent/`). -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

/-- Theorem 3.7 (level sets at every supergradient, `02-results.tex:97–107`). For `1/2 < q₀ < 1 < q₁`, `J = (q₀, q₁)`,
`γ₀` is an existential constant of the data, `q₀`, `q₁` (`γ₀ ≤ γ_B`, a constant of another statement, is not
restated). For every `γ ≤ γ₀` and every law, with `T` as in Theorem 3.6 and `F(t) = inf_{b ∈ [q₀, q₁]} (bt − T(b))`:
if `b ∈ J` and `t ∈ [T'_+(b), T'_-(b)]`, then `F(t) = bt − T(b)`; and almost surely, for each `V ∈ {D, A_*}`, every
`μ ∈ {τ} ∪ {μ_ξ : ξ ∈ 𝕊^{d−1}}` with `μ(V) > 0` and every `t ∈ ⋃_{b ∈ J} [T'_+(b), T'_-(b)]`,
`dim_H E_μ(t; V) = dim_P E_μ(t; V) = F(t)`. -/
theorem levels_supergradient (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q0 q1 : ℝ, 1 / 2 < q0 → q0 < 1 → 1 < q1 →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc (2 * q0) (2 * q1), IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        let F : ℝ → ℝ := fun t ↦ ⨅ b : Set.Icc q0 q1, ((b : ℝ) * t - T b)
        (∀ b ∈ Set.Ioo q0 q1, ∀ t : ℝ, derivWithin T (Set.Ioi b) b ≤ t →
          t ≤ derivWithin T (Set.Iio b) b → F t = b * t - T b) ∧
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∀ (V : Set (Vec d)) (hV : IsOpen V), (V = cube 0 0 ∨ V = cube 0 (-2)) →
            0 < energyMeasureOf s (μ ω) hA V →
            ∀ b ∈ Set.Ioo q0 q1, ∀ t : ℝ, derivWithin T (Set.Ioi b) b ≤ t →
              t ≤ derivWithin T (Set.Iio b) b →
              hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) = (F t : EReal) ∧
              packingDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) = (F t : EReal) :=
  Levels.Sets.levels_supergradient_of_oneParent d hd cstar hcstar κ hκ (Levels.Sets.eventually_hasChildren d hd cstar hcstar κ hκ)

end ScalarMultifractal.Provider
