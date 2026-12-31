module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # `kernelK`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:327`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `K_t(x, y) := ∫_0^t k₀(e^s (x - y)) ds` for `t ≥ 0` (Definition 4.1, `01-statements.tex:328`). -/
noncomputable def kernelK (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s in (0 : ℝ)..t, k₀ (Real.exp s • (x - y))

end MatrixChaos
