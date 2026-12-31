module

import IntermittentField.Provider.existsUnique_isInviscidLimit
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsInviscidLimit

/-! # `existsUnique_isInviscidLimit`

Source: *The intermittent field*, `sections/01-statements.tex:172-177`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1(a), existence: there is `γ_A` such that for `γ ≤ γ_A` and every law, almost surely,
for all `m` and `ξ`, the inviscid limit `u⁰_m[ξ]` exists (and is unique). -/
theorem existsUnique_isInviscidLimit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u :=
  by exact IntermittentField.Provider.existsUnique_isInviscidLimit d hd cstar hcstar

end

end IntermittentField
