module

import MatrixChaos.Provider.exists_isEdgeFamily
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.RootedMetricTree

/-! # `exists_isEdgeFamily`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:139`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Non-vacuity of Definition 2.7 (not a statement of the paper): for every tree and every family of
random matrices `Y` (modulo null sets) on a probability space, an edge family with the laws of `Y`
exists. -/
theorem exists_isEdgeFamily {m : ℕ} (T : RootedMetricTree m) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] (Y : ℝ≥0 → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsEdgeFamily T P Ξ P₀ Y :=
  by exact MatrixChaos.Provider.exists_isEdgeFamily T Y

end MatrixChaos
