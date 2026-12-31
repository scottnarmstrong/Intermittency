module

import IntermittentField.Provider.tendsto_cells_separated_inviscid
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix

/-! # `tendsto_cells_separated_inviscid`

Source: *The intermittent field*, `sections/01-statements.tex:304-318`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.7(c) at `ν = 0`: separated cells. `P = 3^{n₁}p + □_{n₁}` uniform in
`𝒞_{n₁}(□_{m−2})`; given `P`, `(Q, Q')` uniform among the ordered pairs of cells of `𝒞_{n₂}(P)`
with centres `|y − y'|_∞ ≥ α 3^{n₁}`; the limit `(X₂X₁, X₂'X₁)` (`Xl 0 = X₁`, `Xl 1 = X₂`,
`Xl 2 = X₂'`), with the energy tensors and polynomial growth. -/
theorem tendsto_cells_separated_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (α : ℝ) (hα : 0 < α ∧ α < 1 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n₁ n₂ : ℕ → ℤ)
    (hn : ∀ N, n₂ N < n₁ N ∧ n₁ N ≤ m N - 2)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam₁ lam₂ : ℝ)
    (hlam : 0 ≤ lam₁ ∧ lam₁ < lam₂)
    (hlim₁ : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n₁ N)) atTop (𝓝 lam₁))
    (hlim₂ : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n₂ N)) atTop (𝓝 lam₂)) :
    haveI : NeZero d := ⟨by omega⟩
    let Pairs : ℕ → (Fin d → ℤ) → Set ((Fin d → ℤ) × (Fin d → ℤ)) := fun N p ↦
      {c | c.1 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cellIndex d (n₂ N) (n₁ N) ∧
        c.2 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cellIndex d (n₂ N) (n₁ N) ∧
        α * (3 : ℝ) ^ n₁ N ≤ ‖latticePt (n₂ N) c.1 - latticePt (n₂ N) c.2‖}
    let X : ℕ → (Fin d → ℤ) × (Fin d → ℤ) → (ℤ → ShellField d) →
        (Mat d × Mat d) × (Mat d × Mat d) :=
      fun N c ω ↦
        ((inviscidCellMatrix (m N) (latticePt (n₂ N) c.1) (n₂ N) ω,
            ((volume (cube (latticePt (n₂ N) c.1) (n₂ N))).toReal)⁻¹ •
              Mγ N ω (cube (latticePt (n₂ N) c.1) (n₂ N))),
          (inviscidCellMatrix (m N) (latticePt (n₂ N) c.2) (n₂ N) ω,
            ((volume (cube (latticePt (n₂ N) c.2) (n₂ N))).toReal)⁻¹ •
              Mγ N ω (cube (latticePt (n₂ N) c.2) (n₂ N))))
    let E : ℕ → ((Mat d × Mat d) × (Mat d × Mat d) → ℝ) → (ℤ → ShellField d) → ℝ := fun N g ω ↦
      cellAvg (cellIndex d (n₁ N) (m N - 2)) fun p ↦
        (∑ᶠ c : Pairs N p, g (X N c ω)) / Nat.card (Pairs N p)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Xl : Fin 3 → Ω₁ → Mat d), iIndepFun Xl P₁ →
      IdentDistrib (Xl 0) (MatrixChaos.brownianSL hG₀ lam₁.toNNReal) P₁ P₀ →
      IdentDistrib (Xl 1) (MatrixChaos.brownianSL hG₀ (lam₂ - lam₁).toNNReal) P₁ P₀ →
      IdentDistrib (Xl 2) (MatrixChaos.brownianSL hG₀ (lam₂ - lam₁).toNNReal) P₁ P₀ →
      let Y : Ω₁ → (Mat d × Mat d) × (Mat d × Mat d) := fun ω ↦
        ((Xl 1 ω * Xl 0 ω, Real.exp (-lam₂) • ((Xl 1 ω * Xl 0 ω).transpose * (Xl 1 ω * Xl 0 ω))),
          (Xl 2 ω * Xl 0 ω, Real.exp (-lam₂) • ((Xl 2 ω * Xl 0 ω).transpose * (Xl 2 ω * Xl 0 ω))))
      (∀ᶠ N in atTop, ∀ p ∈ cellIndex d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
        AEMeasurable (X N c) (M N).P.toMeasure) ∧
      (∀ g : ((Mat d × Mat d) × (Mat d × Mat d)) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, E N g ω ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Mat d × Mat d) × (Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ p ∈ cellIndex d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
          Integrable (fun ω ↦ g (X N c ω)) (M N).P.toMeasure) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ ω, E N g ω ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) :=
  by exact IntermittentField.Provider.tendsto_cells_separated_inviscid d hd cstar hcstar α hα γ hγ hγ0 M hM hRot m n₁ n₂ hn Mγ hMγ lam₁ lam₂ hlam hlim₁ hlim₂

end

end IntermittentField
