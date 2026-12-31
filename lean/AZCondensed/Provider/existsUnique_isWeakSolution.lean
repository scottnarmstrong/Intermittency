module

public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import AZCondensed.Frozen.Defs.IsWeakSolution
import AZCondensed.Model.Solution.WeakSolution

/-! Proof of the theorem `existsUnique_isWeakSolution`.

Adapted from `AnomalousScaling/Provider/existsUnique_isWeakSolution.lean`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Provider

noncomputable section

variable {d : ℕ}

theorem existsUnique_isWeakSolution [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U) :
    ∃! w : ZeroTraceSobolev U, IsWeakSolution U a ξ g w := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, fun v ↦ by simp, fun w _ ↦ ZeroTraceSobolev.ext ?_ ?_⟩ <;>
      exact Lp.ext (by simp [volumeMeasureOn, Filter.EventuallyEq])
  · exact Model.existsUnique_weakSolution ⟨hU.1, hU.2, hne⟩ ha ξ g

end

end AZCondensed.Provider
