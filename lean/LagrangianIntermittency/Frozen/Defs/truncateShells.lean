module

public import AnomalousScaling.Frozen.Defs.zeroShell

/-! # `truncateShells`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:74-76, sections/07-diffusion.tex:9-11`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `ω^{(m)}`: the sample in which the shells of scale above `m` are removed (`01-statements.tex:75`, `07:9`). -/
@[expose] def truncateShells (m : ℤ) (ω : ℤ → ShellField d) : ℤ → ShellField d :=
  fun k ↦ if k ≤ m then ω k else zeroShell

end

end LagrangianIntermittency
