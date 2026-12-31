module

public import MatrixChaos.Frozen.Defs.meshIncrement
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `expProduct`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:96-100`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The product of exponentials `e^{β Δ_{N-1}} ⋯ e^{β Δ_1} e^{β Δ_0}` of (e.bm.mesh). -/
noncomputable def expProduct (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (T : ℝ≥0)
    (N : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((List.range N).reverse.map fun j => NormedSpace.exp (β • meshIncrement G T N j ω)).prod

end MatrixChaos
