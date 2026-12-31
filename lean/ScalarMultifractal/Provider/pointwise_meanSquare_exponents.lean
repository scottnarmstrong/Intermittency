module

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
import ScalarMultifractal.Points.Exponents

/-! # Pointwise and mean-square exponents (Theorem 3.9)

Source: `sections/02-results.tex:123-128`. The proof is in `Points/Exponents.lean`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- Theorem 3.9 (pointwise and mean-square exponents), in the form. -/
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
  Points.exists_ae_osc_exponents d hd cstar hcstar κ hκ

end

end ScalarMultifractal.Provider
