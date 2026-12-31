module

public import AnomalousScaling.Frozen.Defs.cellIndex

/-! # `subcubeIndex` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `3^k ℤ^d ∩ □_l`, as the set of `z ∈ ℤ^d` with `3^n z` in it. -/
def subcubeIndex (d : ℕ) (n k l : ℤ) : Set (Fin d → ℤ) :=
  {z | (∀ i, (3 : ℤ) ^ (k - n).toNat ∣ z i) ∧ z ∈ cellIndex d n l}

end

end AnomalousScaling
