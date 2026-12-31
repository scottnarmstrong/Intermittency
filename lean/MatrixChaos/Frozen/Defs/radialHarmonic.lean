module

public import MatrixChaos.Frozen.Defs.euclidNorm

/-! # `radialHarmonic`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:184`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The function `g(y) := |y|^p h(y / |y|)` of Proposition 2.10. -/
noncomputable def radialHarmonic (p : ℝ) (h : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  euclidNorm y ^ p * h ((euclidNorm y)⁻¹ • y)

end MatrixChaos
