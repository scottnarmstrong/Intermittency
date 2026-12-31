module

public import AnomalousScaling.Exports.ShellPolish
public import QuenchedIntermittency.Frozen.Defs.Separation_qidirB_lambdaG

/-! # `Separation.qidirB_strain`

Source: *Quenched intermittency*, `sections/08-separation.tex:36-39`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions AnomalousScaling

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

/-- `D_str = λ_G diag(1, -1/(d-1), …, -1/(d-1))` (`e.sep.strain`, `08-separation.tex:35`). -/
@[expose] noncomputable def qidirB_strain (d : ℕ) [NeZero d] (cG : ℝ) : Mat d :=
  Matrix.diagonal fun a ↦ qidirB_lambdaG d cG * (if a = 0 then 1 else -(1 / ((d : ℝ) - 1)))

end QuenchedIntermittency.Separation
