module

public import LagrangianIntermittency.Frozen.Defs.stoppedTime

/-! # `pathDissipation`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:78-92`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `A_t = ∫_0^{t∧T(U)} 2ν |∇u(X_s)|² ds` (`01-statements.tex:83`), with the representative `g` of
`∇u`, in `ℝ≥0∞`. -/
@[expose] def pathDissipation (U : Set (Vec d)) (ν : ℝ) (g : Vec d → Vec d) (t : ℝ≥0)
    (w : ContinuousPath (Vec d)) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ico (0 : ℝ) (stoppedTime U t w),
    ENNReal.ofReal (2 * ν * vecNormSq (g (w s.toNNReal)))

end

end LagrangianIntermittency
