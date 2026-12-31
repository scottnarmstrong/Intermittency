module

public import AnomalousScaling.Exports.ShellPolish

/-! # `Separation.qicm_coord`

Source: *Quenched intermittency*,
`sections/08-separation.tex:4, sections/08-separation.tex:43, sections/08-separation.tex:52`. -/

public section

open MeasureTheory ProbabilityTheory TopologicalSpace Homogenization
open Algsuperdiff.Frozen.Assumptions AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The point values of the shells, as a process on the shell sequences. -/
@[expose] def qicm_coord (t : ℤ × Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) : ℝ :=
  ω t.1 t.2.1 t.2.2.1 t.2.2.2

end QuenchedIntermittency.Separation
