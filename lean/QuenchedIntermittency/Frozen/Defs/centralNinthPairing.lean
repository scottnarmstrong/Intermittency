module

public import IntermittentField.Signed.Ninth.Defs
public import SpontaneousStochasticity.Frozen.Defs.ShellSequence

/-! # `centralNinthPairing`

Source: *Quenched intermittency*, `sections/01-statements.tex:193, sections/07-flat.tex:107`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Set Topology TopologicalSpace Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The pairing with the matrix of viscous gradients restricted to the open central ninth. -/
@[expose] def centralNinthPairing [NeZero d] (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (Φ : CnTest d) : ℝ :=
  MatrixChaos.funPairing (MatrixChaos.testMatrix Φ) (fun x ↦
    (cube (0 : Vec d) (-2)).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x))

end

end QuenchedIntermittency
