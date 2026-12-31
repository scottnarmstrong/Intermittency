module

public import AnomalousScaling.Frozen.Defs.cellIndex

/-! # `pairCells` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The cells `y ∈ 3^n ℤ^d ∩ I'_i` of the pair `i`. -/
def pairCells (d : ℕ) (n L' : ℤ) (i : (Fin d → ℤ) × (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {y | y - i.2 ∈ cellIndex d n (L' - 2)}

end

end AnomalousScaling
