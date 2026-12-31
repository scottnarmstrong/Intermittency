module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.IsWeakSolution
import AnomalousScaling.Model.Solution.WeakSolution

/-! Proof of the theorem `existsUnique_isWeakSolution`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem existsUnique_isWeakSolution [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U) :
    ∃! w : ZeroTraceSobolev U, IsWeakSolution U a ξ g w := by
  exact Model.existsUnique_weakSolution hU ha ξ g

end

end AnomalousScaling.Provider
