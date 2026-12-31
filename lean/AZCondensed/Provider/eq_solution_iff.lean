module

public import AZCondensed.Frozen.Defs.solutionZeroTrace

/-! Proof of the theorem `eq_solution_iff`.

Adapted from `AnomalousScaling/Provider/eq_solution_iff.lean`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Provider

noncomputable section

variable {d : ℕ}

theorem eq_solution_iff [NeZero d] (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U)
    (a : CoeffField d) (ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U)
    (w : ZeroTraceSobolev U) : w = solutionZeroTrace U hU a ha ξ g ↔ IsWeakSolution U a ξ g w := by
  have h := Classical.choose_spec (existsUnique_isWeakSolution hU ha ξ g)
  exact ⟨fun hw ↦ hw ▸ h.1, h.2 w⟩

end

end AZCondensed.Provider
