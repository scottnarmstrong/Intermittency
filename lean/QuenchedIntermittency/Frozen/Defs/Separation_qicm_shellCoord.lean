module

public import AnomalousScaling.Exports.ShellPolish

/-! # `Separation.qicm_shellCoord`

Source: *Quenched intermittency*,
`sections/08-separation.tex:4, sections/08-separation.tex:43, sections/08-separation.tex:52`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The point values of one shell, as a process on the shell fields. -/
@[expose] def qicm_shellCoord (t : Vec d × Fin d × Fin d) (j : ShellField d) : ℝ :=
  j t.1 t.2.1 t.2.2

end QuenchedIntermittency.Separation
