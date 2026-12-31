module

import LagrangianIntermittency.Provider.refined_similarity_cell
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.cubeMatrix
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.dissipation

/-! # `refined_similarity_cell`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:230-238`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Proposition 3.10 (`01-statements.tex:230–238`): the three ratios of `e.ratios` (`0/0 = 0`) are bounded in
`L^r(ℙ)`, `1 ≤ r ≤ c/γ`. `‖u − (u)_Q‖_{L̲²(Q)} = 3^n M_n(Q)` and `‖u − (u)_{Q̂}‖_{L̲²(Q̂)} = 3^{n+2}
M_{n+2}(Q)` with *The intermittent field*'s `chainOscillation`. -/
theorem refined_similarity_cell (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ c →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → ∀ y ∈ cellIndex d n (m - 2), ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      haveI : NeZero d := ⟨by omega⟩
      let Q := cube (latticePt n y) n
      let TD : (ℤ → ShellField d) → ℝ := fun ω ↦ diffusiveTime M n * dissipation M m Q ξ ω
      let r₁ : (ℤ → ShellField d) → ℝ := fun ω ↦
        (3 : ℝ) ^ n * Book.Ch02.vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 Q ω) ξ) /
          Real.sqrt (TD ω)
      let r₂ : (ℤ → ShellField d) → ℝ := fun ω ↦
        (3 : ℝ) ^ n * chainOscillation M m ξ n y n ω / Real.sqrt (TD ω)
      let r₃ : (ℤ → ShellField d) → ℝ := fun ω ↦
        Real.sqrt (TD ω) / ((3 : ℝ) ^ (n + 2) * chainOscillation M m ξ n y (n + 2) ω)
      ∀ r : ℝ, 1 ≤ r → r ≤ c / γ →
        AEMeasurable r₁ M.P.toMeasure ∧ AEMeasurable r₂ M.P.toMeasure ∧
        AEMeasurable r₃ M.P.toMeasure ∧
        eLpNorm r₁ (ENNReal.ofReal r) M.P.toMeasure ≤ ENNReal.ofReal C ∧
        eLpNorm r₂ (ENNReal.ofReal r) M.P.toMeasure ≤ ENNReal.ofReal C ∧
        eLpNorm r₃ (ENNReal.ofReal r) M.P.toMeasure ≤ ENNReal.ofReal C :=
  by exact LagrangianIntermittency.Provider.refined_similarity_cell d hd cstar hcstar κ hκ

end

end LagrangianIntermittency
