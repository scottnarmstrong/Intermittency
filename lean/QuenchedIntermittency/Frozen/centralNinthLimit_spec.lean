module

import QuenchedIntermittency.Provider.centralNinthLimit_spec
public import QuenchedIntermittency.Frozen.Defs.centralNinthLimit

/-! # `centralNinthLimit_spec`

Source: *Quenched intermittency*, `sections/01-statements.tex:193, sections/07-flat.tex:107`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Set Topology TopologicalSpace Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The limit class contains exactly the a.e. class of any representative satisfying the convergence. -/
theorem centralNinthLimit_spec [NeZero d] (M : ABKModel d) (γ : ℝ)
    (h : ∃! G : Germ (ae M.P.toMeasure) (CnTest d → ℝ),
      ∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G)
    (G : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) :
    (∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G) ↔
      G = centralNinthLimit M γ h :=
  by exact QuenchedIntermittency.Provider.centralNinthLimit_spec M γ h G

end

end QuenchedIntermittency
