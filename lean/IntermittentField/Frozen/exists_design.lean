module

import IntermittentField.Provider.exists_design
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import IntermittentField.Frozen.Defs.Design_IsUniform

/-! # `exists_design`

Source: *The intermittent field*, `sections/01-statements.tex:491-510`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Designs exist: for all scales `n_j ≤ n_*`, a uniform design with marginal constant `1`. -/
theorem exists_design (r : ℕ) (nstar : ℤ) (n : Fin r → ℤ) (hn : ∀ j, n j ≤ nstar) :
    ∃ D : Design d r, D.ambient = nstar ∧ D.slot = n ∧ D.IsUniform ∧ D.HasMarginalConstant 1 :=
  by exact IntermittentField.Provider.exists_design r nstar n hn

end

end IntermittentField
