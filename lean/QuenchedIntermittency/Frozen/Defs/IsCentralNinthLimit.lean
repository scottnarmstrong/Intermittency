module

public import QuenchedIntermittency.Frozen.Defs.centralNinthPairing

/-! # `IsCentralNinthLimit`

Source: *Quenched intermittency*, `sections/01-statements.tex:193, sections/07-flat.tex:107`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Set Topology TopologicalSpace Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The matrix representative of the simultaneous central-ninth limit, at all s > γ/2 and p ≥ 1. -/
@[expose] def IsCentralNinthLimit [NeZero d] (M : ABKModel d) (γ : ℝ)
    (T : (ℤ → ShellField d) → CnTest d → ℝ) : Prop :=
  (∀ ω, IsLinearMap ℝ (T ω)) ∧ ∀ s : ℝ, γ / 2 < s → ∀ p : ℝ, 1 ≤ p →
    (∀ ν : {v : ℝ // 0 < v}, AEMeasurable (fun ω ↦
      MatrixChaos.sobolevNegNorm s (fun Φ ↦ centralNinthPairing ν ω Φ - T ω Φ))
      M.P.toMeasure) ∧
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω,
      MatrixChaos.sobolevNegNorm s (fun Φ ↦ centralNinthPairing ν ω Φ - T ω Φ) ^ p
        ∂M.P.toMeasure) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)

end

end QuenchedIntermittency
