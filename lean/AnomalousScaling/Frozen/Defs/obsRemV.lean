module

public import AnomalousScaling.Frozen.Defs.remainderV

/-! # `obsRemV` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- The observation `r^v_y = (R^v_{i,y})ᵗ e'`. -/
def obsRemV (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d)
    {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) : Vec d :=
  matVecMul (matTranspose (remainderV M hs y ω)) e'

end

end AnomalousScaling
