module

public import QuenchedIntermittency.Frozen.Defs.gradOfPartials

/-! Proof of the theorem `QuenchedIntermittency.gradOfPartials_apply_single` (`sections/01-statements.tex:163-167`). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency.Provider

variable {d : ℕ}

theorem gradOfPartials_apply_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Vec d →L[ℝ] E) : gradOfPartials (fun l ↦ L (Pi.single l 1)) = L := by
  ext1 v
  simp only [gradOfPartials, _root_.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  conv_rhs => rw [pi_eq_sum_univ v]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

end QuenchedIntermittency.Provider
