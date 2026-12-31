module

import MatrixChaos.Provider.identDistrib_transpose_brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # `identDistrib_transpose_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:94`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(ii), last sentence: for each fixed `t ≥ 0`, `𝐅_tᵗ` has the law of `𝐅_t`. -/
theorem identDistrib_transpose_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (t : ℝ≥0) :
    IdentDistrib (fun ω => (brownianSL hG t ω)ᵀ) (brownianSL hG t) P P :=
  by exact MatrixChaos.Provider.identDistrib_transpose_brownianSL hd hG t

end MatrixChaos
