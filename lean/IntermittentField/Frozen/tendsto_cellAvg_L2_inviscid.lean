module

import IntermittentField.Provider.tendsto_cellAvg_L2_inviscid
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix

/-! # `tendsto_cellAvg_L2_inviscid`

Source: *The intermittent field*, `sections/01-statements.tex:384-397`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.12(a) at `ν = 0`, under the hypotheses of Corollary 3.7(a): one environment,
`⨍_Q g(𝔹_Q, 𝕐_Q) → E g(F_λ, e^{−λ}F_λᵗF_λ)` in `L²(P)` for continuous `g` of polynomial growth. -/
theorem tendsto_cellAvg_L2_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    ∀ g : Mat d × Mat d → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      Integrable (fun ω ↦ g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω, Real.exp (-lam) •
        ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω).transpose *
          MatrixChaos.brownianSL hG₀ lam.toNNReal ω))) P₀ ∧
      Tendsto (fun N ↦ eLpNorm (fun ω ↦ cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦
          g (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω,
            ((volume (cube (latticePt (n N) (y : Fin d → ℤ)) (n N))).toReal)⁻¹ •
          Mγ N ω (cube (latticePt (n N) (y : Fin d → ℤ)) (n N)))) -
          ∫ ω₀, g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀, Real.exp (-lam) •
            ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀).transpose *
              MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀)) ∂P₀) 2 (M N).P.toMeasure)
        atTop (𝓝 0) :=
  by exact IntermittentField.Provider.tendsto_cellAvg_L2_inviscid d hd cstar hcstar γ hγ hγ0 M hM hRot m n hn Mγ hMγ lam hlam hlim

end

end IntermittentField
