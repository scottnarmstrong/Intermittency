module

public import IntermittentField.Frozen.Defs.IsSobolevPairing

/-! Proof of the theorem `IntermittentField.IsSobolevPairing.unique`
(`sections/07-inviscid.tex:184, sections/07-inviscid.tex:195`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Matrix
open scoped ENNReal NNReal Pointwise

namespace IntermittentField.Provider

variable {d : ℕ}

theorem IsSobolevPairing.unique {s : ℝ}
    {L : (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Mat d} {c c' : ℝ}
    (h : IsSobolevPairing s L g c) (h' : IsSobolevPairing s L g c') : c = c' := by
  obtain ⟨⟨φ, hφ⟩, hc⟩ := h
  exact tendsto_nhds_unique (hc φ hφ) (h'.2 φ hφ)

end IntermittentField.Provider
