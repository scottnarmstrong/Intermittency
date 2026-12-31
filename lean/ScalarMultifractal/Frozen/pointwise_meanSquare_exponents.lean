module

import ScalarMultifractal.Provider.pointwise_meanSquare_exponents
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.lowerOscillationOrder
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.upperOscillationOrder
public import ScalarMultifractal.Frozen.Defs.lowerOscExponent
public import ScalarMultifractal.Frozen.Defs.upperOscExponent

/-! # `pointwise_meanSquare_exponents`

Source: *The multifractal structure*, `sections/02-results.tex:123-128`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Theorem 3.9 (pointwise and mean-square exponents, `02-results.tex:123–128`). `γ_pt` is an
existential constant of the data (`γ_pt ≤ γ_B`, a constant of another statement, is not restated).
For every `γ ≤ γ_pt`, every law and every energy measure, almost surely, for every unit `ξ` and
every `x ∈ D`: `u_ξ` is square integrable on small balls around `x` (the certificate `ϑ^±_ξ(x)`
take) and `H^-_ξ(x) = ϑ^-_ξ(x) = g(dim_loc(μ_ξ, x))`, `H^+_ξ(x) = ϑ^+_ξ(x) = g(Dim_loc(μ_ξ, x))`. -/
theorem pointwise_meanSquare_exponents (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γpt : ℝ, 0 < γpt ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γpt →
      let g : EReal → EReal := fun t ↦ ((1 - γ / 2 - (d : ℝ) / 2 : ℝ) : EReal) + ((1 / 2 : ℝ) : EReal) * t
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (x : Vec d)
        (hx : x ∈ cube (0 : Vec d) 0),
        ∃ hu : ∀ᶠ r in 𝓝[>] (0 : ℝ),
            MemLp (inviscidSolution 0 ξ ω) 2 (volume.restrict (Metric.ball x r)),
          lowerOscExponent ξ hξ ω x hx = lowerOscillationOrder ξ hξ ω x hx hu ∧
          lowerOscillationOrder ξ hξ ω x hx hu = g (lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x) ∧
          upperOscExponent ξ hξ ω x hx = upperOscillationOrder ξ hξ ω x hx hu ∧
          upperOscillationOrder ξ hξ ω x hx hu = g (upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x) :=
  by exact ScalarMultifractal.Provider.pointwise_meanSquare_exponents d hd cstar hcstar κ hκ

end

end ScalarMultifractal
