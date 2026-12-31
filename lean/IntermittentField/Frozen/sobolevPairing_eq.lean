module

import IntermittentField.Provider.sobolevPairing_eq
public import IntermittentField.Frozen.Defs.sobolevPairing

/-! # `sobolevPairing_eq`

Source: *The intermittent field*, `sections/07-inviscid.tex:184, sections/07-inviscid.tex:195`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Matrix
open scoped ENNReal NNReal Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Characterization of `sobolevPairing` (proved). -/
theorem sobolevPairing_eq {s : ℝ}
    {L : (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Mat d} {c : ℝ} (h : IsSobolevPairing s L g c) :
    sobolevPairing s L g = c :=
  by exact IntermittentField.Provider.sobolevPairing_eq h

end

end IntermittentField
