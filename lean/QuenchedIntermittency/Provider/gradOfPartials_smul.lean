module

public import QuenchedIntermittency.Frozen.Defs.gradOfPartials

/-! Proof of the theorem `QuenchedIntermittency.gradOfPartials_smul` (`sections/01-statements.tex:163-167`). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency.Provider

variable {d : ℕ}

theorem gradOfPartials_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (a : Fin d → E) : gradOfPartials (c • a) = c • gradOfPartials a := by
  ext1 v; simp [gradOfPartials, _root_.sum_apply, Finset.smul_sum, smul_comm c]

end QuenchedIntermittency.Provider
