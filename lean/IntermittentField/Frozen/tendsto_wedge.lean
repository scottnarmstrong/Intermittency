module

import IntermittentField.Provider.tendsto_wedge
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MatrixChaos.Frozen.Defs.aK
public import MatrixChaos.Frozen.Defs.bK
public import MatrixChaos.Frozen.Defs.wedgeNorm

/-! # `tendsto_wedge`

Source: *The intermittent field*, `sections/01-statements.tex:320-339`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.8(b) at `ν > 0`, under the hypotheses of Corollary 3.7(a): wedges.
`w_Q = |𝔹_Qe_1 ∧ ⋯ ∧ 𝔹_Qe_k|` (MatrixChaos's `wedgeNorm`); `log w_Q` (in `[−∞, ∞)`, as an
`EReal`) converges in law to `𝒩(a_kλ, b_kλ)`, and `E[w_Q^p] → exp(k(d−k)/(d−1) A_d(p) λ)`. -/
theorem tendsto_wedge (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ d) (e : Fin k → Vec d)
    (he : ∀ a b, vecDot (e a) (e b) = if a = b then 1 else 0) :
    haveI : NeZero d := ⟨by omega⟩
    let w : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun N y ω ↦
      MatrixChaos.wedgeNorm fun a ↦ matVecMul (cubeMatrix (M N).nu_pos (m N) 0
        (cube (latticePt (n N) y) (n N)) ω) (e a)
    (∀ g : EReal →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2))
          (fun y ↦ g (ENNReal.log (ENNReal.ofReal (w N y ω)))) ∂(M N).P.toMeasure) atTop
        (𝓝 (∫ x, g (x : EReal)
          ∂gaussianReal (MatrixChaos.aK d k * lam) (MatrixChaos.bK d k * lam).toNNReal))) ∧
    ∀ p : ℝ, 0 ≤ p →
      Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2))
          fun y ↦ w N y ω ^ p) ∂(M N).P.toMeasure) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (k * (d - k) / (d - 1) * growthExponent d p * lam)))) :=
  by exact IntermittentField.Provider.tendsto_wedge d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam hlam hlim k hk e he

end

end IntermittentField
