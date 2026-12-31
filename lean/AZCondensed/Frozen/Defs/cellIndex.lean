module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
public import Homogenization.Geometry.TriadicCube

/-! # `cellIndex` (Definition 3.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The index set `3^n ℤ^d ∩ □_k` of cell centres `y = 3^n z`, as the set of `z ∈ ℤ^d`. -/
def cellIndex (d : ℕ) (n k : ℤ) : Set (Fin d → ℤ) :=
  {z | ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) ∈ openCubeSet (originCube d k)}

end

end AZCondensed
