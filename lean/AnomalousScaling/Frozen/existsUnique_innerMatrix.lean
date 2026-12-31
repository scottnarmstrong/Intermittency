module

import AnomalousScaling.Provider.existsUnique_innerMatrix
public import AnomalousScaling.Frozen.Defs.cubeAverage

/-! # `existsUnique_innerMatrix` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- Well-definedness of the inner matrix: `ξ ↦ (∇F(V, ξ, 0; a_l))_{I_V}` is linear. -/
theorem existsUnique_innerMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) (l : ℤ) (x : Vec d)
    (ω : ℤ → ShellField d) :
    ∃! Q : Mat d, ∀ ξ, matVecMul Q ξ = cubeAverage hν l x ω (cube x (l - 2)) ξ :=
  by exact AnomalousScaling.Provider.existsUnique_innerMatrix hν l x ω

end

end AnomalousScaling
