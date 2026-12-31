module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # `Design`

Source: *The intermittent field*, `sections/01-statements.tex:491-510`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- A design with `r` slots (Definition 4.2(2)): the ambient scale `n_*`, the slot scales
`n_j ≤ n_*`, and a law `π` on the tuples of cells `Q_j ∈ 𝒞_{n_j}(□_{n_*})`, a cell
`Q_j = 3^{n_j} z_j + □_{n_j}` being recorded by its index `z_j`. -/
structure Design (d r : ℕ) where
  /-- The ambient scale `n_*`. -/
  ambient : ℤ
  /-- The slot scales `n_j`. -/
  slot : Fin r → ℤ
  slot_le : ∀ j, slot j ≤ ambient
  /-- The law `π` of the tuple. -/
  law : PMF ((j : Fin r) → cellIndex d (slot j) ambient)

end

end IntermittentField
