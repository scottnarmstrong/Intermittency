module

public import MatrixChaos.Frozen.Defs.meshIncrement

/-! # `eulerProductRight`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:101`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The Euler product `(Id + Δ_0)(Id + Δ_1) ⋯ (Id + Δ_{N-1})`, the factors in the opposite order
(the order of `d𝐅 = 𝐅 d𝐆`, `01-statements.tex:101`). -/
noncomputable def eulerProductRight (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (T : ℝ≥0)
    (N : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((List.range N).map fun j => 1 + meshIncrement G T N j ω).prod

end MatrixChaos
