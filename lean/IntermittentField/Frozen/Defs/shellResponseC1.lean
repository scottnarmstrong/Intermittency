module

public import IntermittentField.Frozen.Defs.IsShellResponseC1

/-! # `shellResponseC1`

Source: *The intermittent field*, `sections/01-statements.tex:412-414, sections/10-second.tex:59-72,
sections/10-second.tex:88-89`. -/

public section

open MeasureTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `shellResponseC1 F`: the `C¹(D̄)` representative of `shellResponse F` (zero off `D̄`), i.e. the
unique `g` with `IsShellResponseC1 F g` where it exists (choice from an `∃` whose witness is unique by
`IsShellResponseC1.unique`); `0` otherwise (never reached for the fields of Theorem 3.15:
`existsUnique_isShellResponseC1`). For `F = J_i e` it is `v_{i,e} = ψ_i · e` of (e.F.psi). -/
@[expose] def shellResponseC1 [NeZero d] (F : Vec d → Vec d) : Vec d → ℝ :=
  by classical exact if h : ∃ g, IsShellResponseC1 F g then Classical.choose h else 0

end

end IntermittentField
