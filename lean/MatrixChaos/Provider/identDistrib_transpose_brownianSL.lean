module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
import MatrixChaos.Brownian.Law.Transpose

/-! Proof of `MatrixChaos.identDistrib_transpose_brownianSL`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(ii), last sentence: for each fixed `t ≥ 0`, `𝐅_tᵗ` has the law of `𝐅_t`. -/
theorem identDistrib_transpose_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (t : ℝ≥0) :
    IdentDistrib (fun ω => (brownianSL hG t ω)ᵀ) (brownianSL hG t) P P :=
  hG.identDistrib_transpose_brownianSL_apply hd t

end MatrixChaos.Provider
