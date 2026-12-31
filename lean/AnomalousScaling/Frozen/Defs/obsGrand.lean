module

public import AnomalousScaling.Frozen.Defs.grandCell

/-! # `obsGrand` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- The observation `η'_y = Q_{W'_i,y}ᵗ e'`. -/
def obsGrand (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d)
    {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) : Vec d :=
  matVecMul (matTranspose (grandCell M hs y ω)) e'

end

end AnomalousScaling
