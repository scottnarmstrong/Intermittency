module

public import AnomalousScaling.Frozen.Defs.rotCube
public import AnomalousScaling.Frozen.Defs.cellIndex

/-! # `triadicSubcubes` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `𝓠_k(Q)`, the triadic subcubes `R(x + z + □_k)`, `z ∈ 3^k ℤ^d ∩ □_l`, of the rotated cube
`Q = R(x + □_l)`, `k ≤ l` (AZ §5.1). -/
def triadicSubcubes (R : Mat d) (x : Vec d) (l k : ℤ) : Set (Set (Vec d)) :=
  {Q' | ∃ z ∈ cellIndex d k l, Q' = rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k}

end

end AnomalousScaling
