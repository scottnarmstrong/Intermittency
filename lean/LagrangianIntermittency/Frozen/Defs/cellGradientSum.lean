module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor

/-! # `cellGradientSum`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:300-305`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `I_{m,n}(p;ξ) = ⨍_{Q ∈ 𝒞_n(□_{m−2})} (3^{−(m−n)} |𝔹_Q ξ|)^p` in one environment (`01-statements.tex:301`,
`e.H.def`). -/
@[expose] def cellGradientSum (M : ABKModel d) (p : ℝ) (m n : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) : ℝ :=
  haveI := neZero_of_model M
  cellAvg (cellIndex d n (m - 2)) fun y ↦
    ((3 : ℝ) ^ (-(m - n)) * Book.Ch02.vecNorm
      (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ)) ^ p

end

end LagrangianIntermittency
