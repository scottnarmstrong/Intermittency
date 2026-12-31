module

public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.parentCell
public import AnomalousScaling.Frozen.Defs.childCell
public import AnomalousScaling.Frozen.Defs.grandCell

/-! # `remainderW` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- `R^w_{i,y} = Q_{□_m,y} − Q_{W_z,y}(I + T_z) − Q_{W'_i,y} Σ_i`. -/
def remainderW (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) : Mat d :=
  parentCell M hs y ω - childCell M hs y ω * (1 + blockFresh M hs i ω) -
    grandCell M hs y ω * coarseSlope M hs i ω

end

end AnomalousScaling
