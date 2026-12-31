module

import IntermittentField.Provider.tendsto_log_sin_angle
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # `tendsto_log_sin_angle`

Source: *The intermittent field*, `sections/01-statements.tex:320-339`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.8(c) at `ν > 0`, under the hypotheses of Corollary 3.7(a): angles. `θ_Q` is the
angle between `𝔹_Qe_1` and `𝔹_Qe_2` (the fixed value `θ₀ ∈ [0, π]` if one vanishes); `log sin θ_Q`
(in `[−∞, 0]`, as an `EReal`) converges in law to `log sin θ`, `θ` the angle between `F_λe_1` and
`F_λe_2`, and `E[log sin θ] = −dλ/((d−1)(d+2))`. -/
theorem tendsto_log_sin_angle (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e₁ e₂ : Vec d) (he : vecDot e₁ e₁ = 1 ∧ vecDot e₂ e₂ = 1 ∧ vecDot e₁ e₂ = 0)
    (θ₀ : ℝ) (hθ₀ : 0 ≤ θ₀ ∧ θ₀ ≤ Real.pi) :
    haveI : NeZero d := ⟨by omega⟩
    let ang : Vec d → Vec d → ℝ := fun u v ↦ if u = 0 ∨ v = 0 then θ₀ else
      InnerProductGeometry.angle (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)
    let θQ : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun N y ω ↦
      ang (matVecMul (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω) e₁)
        (matVecMul (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω) e₂)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let θ : Ω₀ → ℝ := fun ω ↦
        ang (matVecMul (MatrixChaos.brownianSL hG₀ lam.toNNReal ω) e₁)
          (matVecMul (MatrixChaos.brownianSL hG₀ lam.toNNReal ω) e₂)
      (∀ g : EReal →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2))
            (fun y ↦ g (ENNReal.log (ENNReal.ofReal (Real.sin (θQ N y ω))))) ∂(M N).P.toMeasure)
          atTop (𝓝 (∫ ω, g (ENNReal.log (ENNReal.ofReal (Real.sin (θ ω)))) ∂P₀))) ∧
      Integrable (fun ω ↦ Real.log (Real.sin (θ ω))) P₀ ∧
      ∫ ω, Real.log (Real.sin (θ ω)) ∂P₀ = -(d * lam) / ((d - 1) * (d + 2)) :=
  by exact IntermittentField.Provider.tendsto_log_sin_angle d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam hlam hlim e₁ e₂ he θ₀ hθ₀

end

end IntermittentField
