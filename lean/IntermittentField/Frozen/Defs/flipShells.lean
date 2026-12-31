module

public import AnomalousScaling.Frozen.Defs.IsShellModel

/-! # `flipShells`

Source: *The intermittent field*, `sections/01-statements.tex:411-418`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The shells with `j_{m−k₀}`, `j_{m−k₁}` replaced by `s₀ j_{m−k₀}`, `s₁ j_{m−k₁}` (`01-statements.tex:418`),
with `s_i = −1` iff `b_i`; the negation is Superdiffusion's `ShellField.negate`, the map of the sign
invariance (J3) (`ShellLawJ3.negation`, `negateSequence`). -/
@[expose] def flipShells (m : ℤ) (k₀ k₁ : ℕ) (b₀ b₁ : Bool) (ω : ℤ → ShellField d) :
    ℤ → ShellField d :=
  Function.update (Function.update ω (m - k₀)
      (if b₀ then ShellField.negate (ω (m - k₀)) else ω (m - k₀)))
    (m - k₁) (if b₁ then ShellField.negate (ω (m - k₁)) else ω (m - k₁))

end

end IntermittentField
