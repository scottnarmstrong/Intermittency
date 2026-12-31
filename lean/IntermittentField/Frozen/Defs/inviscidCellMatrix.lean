module

public import IntermittentField.Frozen.Defs.inviscidSolution

/-! # `inviscidCellMatrix`

Source: *The intermittent field*, `sections/01-statements.tex:179-184`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `𝔹_Q^{(m,0)}` for the cube `Q = c + □_n` (e.A.cells, `01-statements.tex:181`):
`𝔹_Q^{(m,0)} ξ = |Q|⁻¹ ∫_{∂Q} u⁰_m[ξ] n_Q dS`. Its entry `(i, k)` is the flux through the two faces normal to
`e_i` of `u⁰_m[e_k]`, written by Fubini as
`3^{−n} ⨍_Q (u(x with x_i = c_i + 3^n/2) − u(x with x_i = c_i − 3^n/2)) dx`. -/
@[expose] def inviscidCellMatrix [NeZero d] (m : ℤ) (c : Vec d) (n : ℤ) (ω : ℤ → ShellField d) :
    Mat d :=
  Matrix.of fun i k ↦ ((3 : ℝ) ^ n)⁻¹ * volumeAverage (cube c n) fun x ↦
    inviscidSolution m (Pi.single k 1) ω (Function.update x i (c i + (3 : ℝ) ^ n / 2)) -
      inviscidSolution m (Pi.single k 1) ω (Function.update x i (c i - (3 : ℝ) ^ n / 2))

end

end IntermittentField
