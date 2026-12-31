module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian
import MatrixChaos.Brownian.Law.Drivers

/-! Proof of `MatrixChaos.identDistrib_leftBrownian`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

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
  hG.identDistrib_leftBrownian_fdd hG' β t

end MatrixChaos.Provider
