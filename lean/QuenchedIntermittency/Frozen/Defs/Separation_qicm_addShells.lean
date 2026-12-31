module

public import AnomalousScaling.Exports.ShellPolish
public import AnomalousScaling.Weighted.BaseEvent.Events

/-! # `Separation.qicm_addShells`

Source: *Quenched intermittency*, `sections/08-separation.tex:4`. -/

public section

open MeasureTheory ProbabilityTheory TopologicalSpace Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The shell-by-shell sum of two shell sequences. -/
@[expose] noncomputable def qicm_addShells (ω F : ℤ → ShellField d) : ℤ → ShellField d :=
  fun k ↦ ShellField.add (ω k) (F k)

end QuenchedIntermittency.Separation
