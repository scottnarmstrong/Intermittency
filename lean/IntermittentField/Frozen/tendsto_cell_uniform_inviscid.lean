module

import IntermittentField.Provider.tendsto_cell_uniform_inviscid
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix

/-! # `tendsto_cell_uniform_inviscid`

Source: *The intermittent field*, `sections/01-statements.tex:304-318`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.7(a) at `ν = 0`: one cell, `(𝔹_Q, 𝕐_Q) → (F_λ, e^{−λ}F_λᵗF_λ)` in law, with the
expectations of continuous functions of polynomial growth (the corollary's last sentence). -/
theorem tendsto_cell_uniform_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    haveI : NeZero d := ⟨by omega⟩
    let X : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d × Mat d := fun N y ω ↦
      (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω,
        ((volume (cube (latticePt (n N) (y : Fin d → ℤ)) (n N))).toReal)⁻¹ •
          Mγ N ω (cube (latticePt (n N) (y : Fin d → ℤ)) (n N)))
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let Y : Ω₀ → Mat d × Mat d := fun ω ↦
        (MatrixChaos.brownianSL hG₀ lam.toNNReal ω, Real.exp (-lam) •
          ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω).transpose *
            MatrixChaos.brownianSL hG₀ lam.toNNReal ω))
      (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2), AEMeasurable (X N y) (M N).P.toMeasure) ∧
      (∀ g : (Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ g (X N y ω))
          ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))) ∧
      (∀ g : Mat d × Mat d → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2), Integrable (fun ω ↦ g (X N y ω)) (M N).P.toMeasure) ∧
        Integrable (fun ω ↦ g (Y ω)) P₀ ∧
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ g (X N y ω))
          ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))) :=
  by exact IntermittentField.Provider.tendsto_cell_uniform_inviscid d hd cstar hcstar γ hγ hγ0 M hM hRot m n hn Mγ hMγ lam hlam hlim

end

end IntermittentField
