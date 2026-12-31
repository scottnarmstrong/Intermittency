module

public import AnomalousScaling.Frozen.Defs.subcubeIndex

/-! # `pairIndex` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The pairs `i = (z, z')`: `z ∈ 3^{L−2}ℤ^d ∩ □_{m−2}` and `z' ∈ 3^{L'−2}ℤ^d ∩ I_z`. -/
def pairIndex (d : ℕ) (n L' L m : ℤ) : Set ((Fin d → ℤ) × (Fin d → ℤ)) :=
  {i | i.1 ∈ subcubeIndex d n (L - 2) (m - 2) ∧ i.2 - i.1 ∈ subcubeIndex d n (L' - 2) (L - 2)}

end

end AnomalousScaling
