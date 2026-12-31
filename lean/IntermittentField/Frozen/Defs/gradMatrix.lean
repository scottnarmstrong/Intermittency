module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain

/-! # `gradMatrix`

Source: *The intermittent field*, `sections/01-statements.tex:31-54`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `J_m`, the matrix field on `□_m` whose `k`-th column is `∇u_m[e_k]`. -/
@[expose] def gradMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d) :
    Vec d → Mat d :=
  fun x ↦ Matrix.of fun i k ↦ solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField ν m ω)
    (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) (Pi.single k 1) 0 x i

end

end IntermittentField
