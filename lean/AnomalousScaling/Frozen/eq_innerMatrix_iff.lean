module

import AnomalousScaling.Provider.eq_innerMatrix_iff
public import AnomalousScaling.Frozen.Defs.innerMatrix

/-! # `eq_innerMatrix_iff` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The characterization of `Q_V`: `Q_V ξ = (∇F(V, ξ, 0; a_l))_{I_V}`. -/
theorem eq_innerMatrix_iff [NeZero d] {ν : ℝ} (hν : 0 < ν) (l : ℤ) (x : Vec d) (ω : ℤ → ShellField d)
    (Q : Mat d) : Q = innerMatrix hν l x ω ↔
      ∀ ξ, matVecMul Q ξ = cubeAverage hν l x ω (cube x (l - 2)) ξ :=
  by exact AnomalousScaling.Provider.eq_innerMatrix_iff hν l x ω Q

end

end AnomalousScaling
