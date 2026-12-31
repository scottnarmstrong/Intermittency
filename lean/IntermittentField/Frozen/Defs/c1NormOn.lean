module

public import AnomalousScaling.Frozen.Defs.molecularRatio

/-! # `c1NormOn`

Source: *The intermittent field*, `sections/01-statements.tex:421-425`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix DivergenceFormProcess.Form
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The norm of `C¹(K')`: `sup_{K'} |f| + sup_{K'} ‖Df‖` (`⊤` if unbounded). -/
@[expose] def c1NormOn (K : Set (Vec d)) (f : Vec d → Vec d) : ℝ≥0∞ :=
  (⨆ x ∈ K, ‖f x‖ₑ) + ⨆ x ∈ K, ‖fderiv ℝ f x‖ₑ

end

end IntermittentField
