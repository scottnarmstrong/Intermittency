module

public import AZCondensed.Frozen.Defs.haarO
public import AZCondensed.Frozen.Defs.rotStructure

/-! # `sampleStructure` (Section 9.3) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `S_m(p)` of (9.17). -/
def sampleStructure (M : ABKModel d) (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∫⁻ R, ENNReal.ofReal (rotStructure M n e e' p m R ω) ∂haarO d

end

end AZCondensed
