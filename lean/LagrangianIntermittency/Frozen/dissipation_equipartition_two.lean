module

import LagrangianIntermittency.Provider.dissipation_equipartition_two
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Frozen.Defs.dissipation

/-! # `dissipation_equipartition_two`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:481`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Lemma 4.2 (`01-statements.tex:481`), the rate at `K = 2`: `C γ^{1/4} |log γ|^{1/2}` for `γ ≤ c`. -/
theorem dissipation_equipartition_two (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ c →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      let X : (ℤ → ShellField d) → ℝ := fun ω ↦
        ⨆ y : cellIndex d (m - 2) m,
          |dissipation M m (cube (latticePt (m - 2) y) (m - 2)) ξ ω / sigmaBar M m - 1|
      AEMeasurable X M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (X ω) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ)) :=
  by exact LagrangianIntermittency.Provider.dissipation_equipartition_two d hd cstar hcstar

end

end LagrangianIntermittency
