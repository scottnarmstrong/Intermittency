module

public import AnomalousScaling.Frozen.Defs.pairIndex
public import AnomalousScaling.Frozen.Defs.pairCells

/-! # `pairCellAvg` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- `⨍_{i,y} f`: the average over the pairs `i` and the cells `y ∈ 3^n ℤ^d ∩ I'_i`. -/
def pairCellAvg (f : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ) : ℝ :=
  (∑ᶠ i : pairIndex d n L' L m, ∑ᶠ y : pairCells d n L' i.1, f i y) /
    ∑ᶠ i : pairIndex d n L' L m, (Nat.card (pairCells d n L' i.1) : ℝ)

end

end AnomalousScaling
