module

public import QuenchedIntermittency.Frozen.Defs.IsCentralNinthLimit

/-! # `centralNinthLimit`

Source: *Quenched intermittency*, `sections/01-statements.tex:193, sections/07-flat.tex:107`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Set Topology TopologicalSpace Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The simultaneous central-ninth limit, on the domain of its unique-limit characterization. -/
@[expose] def centralNinthLimit [NeZero d] (M : ABKModel d) (γ : ℝ)
    (h : ∃! G : Germ (ae M.P.toMeasure) (CnTest d → ℝ),
      ∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G) :
    Germ (ae M.P.toMeasure) (CnTest d → ℝ) :=
  Classical.choose h

end

end QuenchedIntermittency
