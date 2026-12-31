module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `compInvFlow`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:213-227`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `Y_{s,t} := φ_{s,t}⁻¹` (Definition 3.2, `01-statements.tex:225`), for a flow `φ`; `Y_t := Y_{0,t}`. -/
noncomputable def compInvFlow
    (φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0)
    (ω : Ω) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  Function.invFun (φ s t ω)

end MatrixChaos
