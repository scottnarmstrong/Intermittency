module

public import AZCondensed.Frozen.Defs.normalization
public import AZCondensed.Frozen.Defs.cellMoment

/-! # `rotStructure` (Section 9.3) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `S_{m,R}(p)` of (9.17). -/
def rotStructure (M : ABKModel d) (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) : ℝ :=
  (normalization e' p)⁻¹ * cellMoment M n e e' p m R ω

end

end AZCondensed
