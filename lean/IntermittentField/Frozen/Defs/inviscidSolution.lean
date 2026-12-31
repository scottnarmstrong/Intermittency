module

public import IntermittentField.Frozen.Defs.IsInviscidLimit

/-! # `inviscidSolution`

Source: *The intermittent field*, `sections/01-statements.tex:172-177`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `u⁰_m[ξ](ω)`: the inviscid limit where it exists (`∃!`, chosen); `ℓ_ξ` on the exceptional
realizations, where the source gives no value (Theorem 3.1(a): almost surely the limit exists). -/
@[expose] def inviscidSolution [NeZero d] (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) :
    Vec d → ℝ :=
  by classical exact
    if h : ∃! u, IsInviscidLimit m ξ ω u then Classical.choose h else fun x ↦ vecDot ξ x

end

end IntermittentField
