module

public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.leftBrownian
import MatrixChaos.Frozen.identDistrib_leftBrownian_brownianSL

/-! # Edge laws for the unit-coupling specialization -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Cascade2

variable {d m : ℕ} {T : RootedMetricTree m}
  {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- At the normalized covariance and unit coupling the same edge matrices can be used
for the two Brownian laws. -/
theorem slEdgeFamily_left (hd : 2 ≤ d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P Ξ P₀ (brownianSL hG₀)) :
    IsEdgeFamily T P Ξ P₀ (leftBrownian hG₀ 1) := by
  refine ⟨hΞ.indep, fun E hE => (hΞ.law E hE).trans ?_⟩
  have h := (identDistrib_leftBrownian_brownianSL hd hG₀ 1 hG₀).2 (T.len E).toNNReal
  simpa using h.symm

end MatrixChaos.Cascade2
