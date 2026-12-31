module

import MatrixChaos.Provider.identDistrib_leftBrownian_brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.leftBrownian

/-! # `identDistrib_leftBrownian_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:95`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(iii), last sentence: if `𝖢 = Ĉ`, then `(𝐇_t)_t` has the law of
`(𝐅ᵗ_{β² t})_t` (finite-dimensional distributions, `𝐅` driven by any Brownian motion `G'` on
`sl(d)` with covariance `Ĉ`); in particular `𝐇_t` has the law of `𝐅_{β² t}`. -/
theorem identDistrib_leftBrownian_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (β : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ} (hG' : IsSlBrownian P' G' (1 / 2) (1 / 2)) :
    (∀ {n : ℕ} (t : Fin n → ℝ≥0),
      IdentDistrib (fun ω i => leftBrownian hG β (t i) ω)
        (fun ω' i => (brownianSL hG' (Real.toNNReal (β ^ 2) * t i) ω')ᵀ) P P') ∧
    ∀ t : ℝ≥0,
      IdentDistrib (leftBrownian hG β t) (brownianSL hG' (Real.toNNReal (β ^ 2) * t)) P P' :=
  by exact MatrixChaos.Provider.identDistrib_leftBrownian_brownianSL hd hG β hG'

end MatrixChaos
