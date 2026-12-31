module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import SpontaneousStochasticity.Frozen.ExistsUniqueViscousPathFamily

/-! # `IsInviscidLaw`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:338`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `L` is the inviscid limit at the regular sample `j` (`01-statements.tex:338`, SS Theorem 1.1):
the laws at `x` of SS's viscous family of `j` at viscosity `ν` converge to `L x` in the
Lévy–Prokhorov distance as `ν ↓ 0`, uniformly for `x` in compact sets. -/
@[expose] def IsInviscidLaw (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    (L : Vec d → PathLaw d) : Prop :=
  letI : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  ∀ E : Set (Vec d), IsCompact E → ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
    ∀ ν : {v : ℝ // 0 < v}, ν.1 < delta → ∀ x ∈ E,
      levyProkhorovDist
        (Classical.choose (existsUniqueViscousPathFamily hd hγ j ν).exists x).toMeasure
        (L x).toMeasure < eps

end

end LagrangianIntermittency
