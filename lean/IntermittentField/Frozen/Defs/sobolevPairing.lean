module

public import IntermittentField.Frozen.Defs.IsSobolevPairing

/-! # `sobolevPairing`

Source: *The intermittent field*, `sections/07-inviscid.tex:184, sections/07-inviscid.tex:195`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Matrix
open scoped ENNReal NNReal Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `⟨L, g⟩_{H^{−s}, H^s}`: the unique `c` with `IsSobolevPairing s L g c` where it exists
(choice from an `∃` whose witness is unique by `IsSobolevPairing.unique`); `0` otherwise. -/
@[expose] def sobolevPairing (s : ℝ)
    (L : (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Mat d) : ℝ :=
  by classical exact if h : ∃ c, IsSobolevPairing s L g c then Classical.choose h else 0

end

end IntermittentField
