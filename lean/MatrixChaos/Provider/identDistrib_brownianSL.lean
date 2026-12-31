module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
import MatrixChaos.Brownian.Law.Drivers

/-! Proof of `MatrixChaos.identDistrib_brownianSL`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The law of `(𝐅_{t_1}, …, 𝐅_{t_n})` does not depend on the Brownian motion `G` on `sl(d)`
(well-definedness of "the law of `𝐅`", e.g. `01-statements.tex:139`). -/
theorem identDistrib_brownianSL {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (hG' : IsSlBrownian P' G' (1 / 2) (1 / 2))
    {n : ℕ} (t : Fin n → ℝ≥0) :
    IdentDistrib (fun ω i => brownianSL hG (t i) ω) (fun ω i => brownianSL hG' (t i) ω) P P' :=
  hG.identDistrib_brownianSL_fdd hG' t

end MatrixChaos.Provider
