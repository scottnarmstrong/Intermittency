module

public import AnomalousScaling.Frozen.existsUnique_innerMatrix

/-! # `innerMatrix` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The inner matrix `Q_V` of the cube `V = x + □_l`. -/
def innerMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) (l : ℤ) (x : Vec d) (ω : ℤ → ShellField d) : Mat d :=
  Classical.choose (existsUnique_innerMatrix hν l x ω)

end

end AnomalousScaling
