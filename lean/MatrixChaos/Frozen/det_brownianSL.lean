module

import MatrixChaos.Provider.det_brownianSL
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # `det_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:89`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(i): almost surely `det 𝐅_t = 1` for every `t ≥ 0` (for every continuous
version of `𝐅`). -/
theorem det_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG)) :
    ∀ᵐ ω ∂P, ∀ t, (Y t ω).det = 1 :=
  by exact MatrixChaos.Provider.det_brownianSL hd hG hY

end MatrixChaos
