module

public import MatrixChaos.Frozen.Defs.meshIncrement

/-! # `eulerProduct`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:96-100`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The Euler product `(Id + β Δ_{N-1}) ⋯ (Id + β Δ_1)(Id + β Δ_0)` of (e.bm.mesh), the later
increments on the left (the order of `d𝐇 = β d𝐆 𝐇`). -/
noncomputable def eulerProduct (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (T : ℝ≥0)
    (N : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((List.range N).reverse.map fun j => 1 + β • meshIncrement G T N j ω).prod

end MatrixChaos
