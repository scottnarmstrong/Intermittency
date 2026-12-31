module

import QuenchedIntermittency.Provider.centralNinthLimit_wellDefined
public import QuenchedIntermittency.Frozen.Defs.IsCentralNinthLimit

/-! # `centralNinthLimit_wellDefined`

Source: *Quenched intermittency*, `sections/01-statements.tex:193, sections/07-flat.tex:107`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Set Topology TopologicalSpace Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Existence and uniqueness of the simultaneous central-ninth limit as an a.e. class. -/
theorem centralNinthLimit_wellDefined (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃! G : Germ (ae M.P.toMeasure) (CnTest d → ℝ),
        ∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G :=
  by exact QuenchedIntermittency.Provider.centralNinthLimit_wellDefined d hd cstar hcstar

end

end QuenchedIntermittency
