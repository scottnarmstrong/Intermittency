module

import IntermittentField.Provider.IsSobolevPairing_unique
public import IntermittentField.Frozen.Defs.IsSobolevPairing

/-! # `IsSobolevPairing.unique`

Source: *The intermittent field*, `sections/07-inviscid.tex:184, sections/07-inviscid.tex:195`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Matrix
open scoped ENNReal NNReal Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The pairing is unique (proved; it makes `sobolevPairing` choice-independent). -/
theorem IsSobolevPairing.unique {s : ℝ}
    {L : (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Mat d} {c c' : ℝ}
    (h : IsSobolevPairing s L g c) (h' : IsSobolevPairing s L g c') : c = c' :=
  by exact IntermittentField.Provider.IsSobolevPairing.unique h h'

end

end IntermittentField
