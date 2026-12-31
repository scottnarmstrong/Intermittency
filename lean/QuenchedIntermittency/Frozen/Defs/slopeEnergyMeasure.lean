module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-! # `slopeEnergyMeasure`

Source: *Quenched intermittency*, `sections/01-statements.tex:305`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- `μ_ξ = ξ·M_γ ξ` (`01-statements.tex:305`) for one realization `μω` of the energy measure, as a
measure: the total variation of the signed measure `E ↦ tr(μω(E) ξξᵗ) = ξ·μω(E)ξ`. The body is the
measure `μe` in `tendsto_dissipation_pair_inviscid` of *The intermittent field*. As in
`dimension_energyMeasure` there (for `tr M_γ`), this is `ξ·M_γ ξ` itself, since `M_γ ≥ 0` almost
surely. -/
@[expose] def slopeEnergyMeasure (ξ : Vec d) (μω : VectorMeasure (Vec d) (Mat d)) :
    Measure (Vec d) :=
  SignedMeasure.totalVariation (μω.mapRange
    ((Matrix.traceAddMonoidHom (Fin d) ℝ).comp (AddMonoidHom.mulRight (Matrix.vecMulVec ξ ξ)))
    (continuous_id.mul continuous_const).matrix_trace)

end

end QuenchedIntermittency
