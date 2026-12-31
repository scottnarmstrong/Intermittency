module

import ScalarMultifractal.Provider.differentiable_at_one
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Frozen.Defs.traceMeasure

/-! # `differentiable_at_one`

Source: *The multifractal structure*, `sections/02-results.tex:313-318`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Theorem 3.23 (differentiability at one, `02-results.tex:313–318`). `γ_diff` is an existential constant of
the data. For `γ ≤ γ_diff` and every law, with `ξ_p` on `[3/2, 5/2]` and `μ_q = ξ_{2q} − γq` on `[3/4, 5/4]`
(value and uniqueness) and `D₀` the number of Theorem 3.22 (characterized by its part (a) for `τ`): the
pressure `T` is differentiable at `q = 1` and `T'(1) = d − μ'(1) = d + γ − 2ξ'(2) = D₀`. -/
theorem differentiable_at_one (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γdiff : ℝ, 0 < γdiff ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γdiff →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc (3 / 2 : ℝ) (5 / 2), IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        (∀ q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), IsDissipationExponent M q (ξe (2 * q) - γ * q) ∧
          ∀ x : ℝ, IsDissipationExponent M q x → x = ξe (2 * q) - γ * q) ∧
        ∃ D0 m ξ2 : ℝ,
          (∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
            ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
              0 < traceMeasure (μ ω) hA (cube 0 0) ∧
              ∀ᵐ x ∂traceMeasure (μ ω) hA, x ∈ closure (cube 0 0) →
                lowerLocalDim (traceMeasure (μ ω) hA) x = D0 ∧
                upperLocalDim (traceMeasure (μ ω) hA) x = D0) ∧
          HasDerivAt (fun q ↦ (d : ℝ) * (q - 1) - (ξe (2 * q) - γ * q)) D0 1 ∧
          HasDerivAt (fun q ↦ ξe (2 * q) - γ * q) m 1 ∧
          HasDerivAt ξe ξ2 2 ∧
          (d : ℝ) - m = D0 ∧ (d : ℝ) + γ - 2 * ξ2 = D0 :=
  by exact ScalarMultifractal.Provider.differentiable_at_one d hd cstar hcstar κ hκ

end

end ScalarMultifractal
