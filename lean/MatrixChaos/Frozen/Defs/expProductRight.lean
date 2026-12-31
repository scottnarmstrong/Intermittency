module

public import MatrixChaos.Frozen.Defs.meshIncrement
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `expProductRight`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:101`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The product of exponentials `e^{Δ_0} e^{Δ_1} ⋯ e^{Δ_{N-1}}`, the factors in the opposite
order (`01-statements.tex:101`). -/
noncomputable def expProductRight (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (T : ℝ≥0)
    (N : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((List.range N).map fun j => NormedSpace.exp (meshIncrement G T N j ω)).prod

end MatrixChaos
