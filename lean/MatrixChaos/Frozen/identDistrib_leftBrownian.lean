module

import MatrixChaos.Provider.identDistrib_leftBrownian
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian

/-! # `identDistrib_leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:139`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The law of `(𝐇_{t_1}, …, 𝐇_{t_n})` does not depend on the Brownian motion `G` on `sl(d)`
(well-definedness of "the law of `𝐇`", used throughout the source, e.g. `01-statements.tex:139`,
`01-statements.tex:149`). -/
theorem identDistrib_leftBrownian {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hG : IsSlBrownian P G σS2 σΩ2) (hG' : IsSlBrownian P' G' σS2 σΩ2) (β : ℝ) {n : ℕ}
    (t : Fin n → ℝ≥0) :
    IdentDistrib (fun ω i => leftBrownian hG β (t i) ω) (fun ω i => leftBrownian hG' β (t i) ω)
      P P' :=
  by exact MatrixChaos.Provider.identDistrib_leftBrownian hG hG' β t

end MatrixChaos
