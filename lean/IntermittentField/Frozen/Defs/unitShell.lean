module

public import AnomalousScaling.Frozen.Defs.molecularRatio

/-! # `unitShell`

Source: *The intermittent field*, `sections/01-statements.tex:411-418`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The unit shell `J^{[k]}(x) = 3^{−γ(m−k)} j_{m−k}(3^{m−k} x)` (`01-statements.tex:411`). -/
@[expose] def unitShell (γ : ℝ) (m : ℤ) (k : ℕ) (ω : ℤ → ShellField d) (x : Vec d) : Mat d :=
  (3 : ℝ) ^ (-(γ * ((m : ℝ) - k))) • ω (m - k) ((3 : ℝ) ^ (m - k : ℤ) • x)

end

end IntermittentField
