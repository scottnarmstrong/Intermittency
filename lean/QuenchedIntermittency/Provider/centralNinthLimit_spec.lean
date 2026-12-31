module

public import QuenchedIntermittency.Frozen.Defs.centralNinthLimit

/-! Proof of the theorem `QuenchedIntermittency.centralNinthLimit_spec`
(`sections/01-statements.tex:193, sections/07-flat.tex:107`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Set Topology TopologicalSpace Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Provider

variable {d : ℕ}

theorem centralNinthLimit_spec [NeZero d] (M : ABKModel d) (γ : ℝ)
    (h : ∃! G : Germ (ae M.P.toMeasure) (CnTest d → ℝ),
      ∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G)
    (G : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) :
    (∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G) ↔
      G = centralNinthLimit M γ h := by
  constructor
  · exact (Classical.choose_spec h).2 G
  · rintro rfl
    exact (Classical.choose_spec h).1

end QuenchedIntermittency.Provider
