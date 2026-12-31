module

import LagrangianIntermittency.Provider.tendsto_share_intense
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import LagrangianIntermittency.Frozen.Defs.dissipation

/-! # `tendsto_share_intense`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:269-274`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Corollary 3.12 (`01-statements.tex:269–274`), the share of the intense cells, with `f = Φ(z)` (`z ∈ ℝ`, so
`Φ⁻¹(f) = z`): `ℙ[Y > s_f] → Φ(z)` and `E[Y 1_{Y > s_f}]/E[Y] → Φ(z + 2√(bλ))`, `Y = D_Q[ξ]/σ̄_m`,
`s_f = exp(−2bλ − 2√(bλ) z)`, `Φ` the standard Gaussian distribution function. -/
theorem tendsto_share_intense (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 < lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (z : ℝ) :
    let b : ℝ := 1 / (d + 2)
    let s : ℝ := Real.exp (-2 * b * lam - 2 * Real.sqrt (b * lam) * z)
    let Y : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun N y ω ↦
      dissipation (M N) (m N) (cube (latticePt (n N) y) (n N)) ξ ω / sigmaBar (M N) (m N)
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        if s < Y N y ω then 1 else 0) ∂(M N).P.toMeasure) atTop
      (𝓝 (ENNReal.ofReal (cdf (gaussianReal 0 1) z))) ∧
    Tendsto (fun N ↦ (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
          if s < Y N y ω then Y N y ω else 0) ∂(M N).P.toMeasure) /
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦ Y N y ω)
          ∂(M N).P.toMeasure) atTop
      (𝓝 (ENNReal.ofReal (cdf (gaussianReal 0 1) (z + 2 * Real.sqrt (b * lam))))) :=
  by exact LagrangianIntermittency.Provider.tendsto_share_intense d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam hlam hlim ξ hξ z

end

end LagrangianIntermittency
