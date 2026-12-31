module

public import QuenchedIntermittency.Frozen.Defs.gradOfPartials

/-! Proof of the theorem `QuenchedIntermittency.gradOfPartials_add` (`sections/01-statements.tex:163-167`). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency.Provider

variable {d : ℕ}

theorem gradOfPartials_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : Fin d → E) :
    gradOfPartials (a + b) = gradOfPartials a + gradOfPartials b := by
  ext1 v; simp [gradOfPartials, _root_.sum_apply, smul_add, Finset.sum_add_distrib]

end QuenchedIntermittency.Provider
