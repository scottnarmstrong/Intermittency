module

public import IntermittentField.Frozen.Defs.sobolevPairing
import IntermittentField.Frozen.IsSobolevPairing_unique

/-! Proof of the theorem `IntermittentField.sobolevPairing_eq`
(`sections/07-inviscid.tex:184, sections/07-inviscid.tex:195`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Matrix
open scoped ENNReal NNReal Pointwise

namespace IntermittentField.Provider

variable {d : ℕ}

theorem sobolevPairing_eq {s : ℝ}
    {L : (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Mat d} {c : ℝ} (h : IsSobolevPairing s L g c) :
    sobolevPairing s L g = c := by
  have hex : ∃ c, IsSobolevPairing s L g c := ⟨c, h⟩
  simp only [sobolevPairing, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique h

end IntermittentField.Provider
