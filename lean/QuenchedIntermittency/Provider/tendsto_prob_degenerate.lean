module

import QuenchedIntermittency.Flat.Every.Degenerate
import QuenchedIntermittency.Frozen.no_flat_zones
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN

/-! Proof of `QuenchedIntermittency.tendsto_prob_degenerate`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Corollary 3.8(c) (`01-statements.tex:209–215`): under (AN), for `γ ≤ γ_A` and every open cube
`Q ⊆ A_*` (`Q = c + (−r, r)^d`, a sup-norm ball), as `ε ↓ 0`,
`ℙ[inf_{ξ ∈ 𝕊^{d−1}} ξ·M_γ(Q)ξ < ε] → 0` and `ℙ[inf_{ξ} ‖u⁰_0[ξ] − (u⁰_0[ξ])_Q‖_{L̲²(Q)} < ε] → 0`
(no rate; fixed law, intensity, cube). The event `inf_ξ … < ε` is written `∃ ξ, … < ε` (the same
event: the infimum of a family bounded below is `< ε` iff some member is). -/
theorem tendsto_prob_degenerate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (c : Vec d) (r : ℝ), 0 < r → Metric.ball c r ⊆ cube 0 (-2) →
        Tendsto (fun ε : ℝ ↦ M.P.toMeasure {ω | ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧
            vecDot ξ (matVecMul (μ ω (Metric.ball c r)) ξ) < ε}) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ε : ℝ ↦ M.P.toMeasure {ω | ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧
            Real.sqrt (⨍ x in Metric.ball c r, (inviscidSolution 0 ξ ω x -
              ⨍ y in Metric.ball c r, inviscidSolution 0 ξ ω y) ^ 2) < ε}) (𝓝[>] 0) (𝓝 0) :=
  by
    exact qievery_tendsto_prob_degenerate_of d hd cstar hcstar
      (no_flat_zones d hd cstar hcstar)

end

end QuenchedIntermittency.Provider
