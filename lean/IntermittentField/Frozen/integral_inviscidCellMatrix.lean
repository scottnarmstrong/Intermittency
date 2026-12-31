module

import IntermittentField.Provider.integral_inviscidCellMatrix
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidCellMatrix

/-! # `integral_inviscidCellMatrix`

Source: *The intermittent field*, `sections/01-statements.tex:179-184`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1(b), the mean (`01-statements.tex:181`): `E 𝔹^{(0,0)}_{A_*} = b_γ I` with
`|b_γ − 1| ≤ C_{d,c*} √γ ≤ 1/4` (`A_* = □_{−2}`), entrywise with integrability. -/
theorem integral_inviscidCellMatrix (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C γA : ℝ, 0 < C ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      C * Real.sqrt γ ≤ 1 / 4 ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℝ, |b - 1| ≤ C * Real.sqrt γ ∧ ∀ i j : Fin d,
        Integrable (fun ω ↦ inviscidCellMatrix 0 0 (-2) ω i j) M.P.toMeasure ∧
        ∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂M.P.toMeasure = b * (1 : Mat d) i j :=
  by exact IntermittentField.Provider.integral_inviscidCellMatrix d hd cstar hcstar

end

end IntermittentField
