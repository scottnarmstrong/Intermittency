module

import MatrixChaos.Provider.det_leftBrownian
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorH

/-! # `det_leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:95`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

variable {σS2 σΩ2 : ℝ}

/-- Proposition 2.5(iii), the determinant: almost surely `det 𝐇_t = e^{-d β² h(𝖢) t / 2}` for
every `t ≥ 0` (for every continuous version of `𝐇`); this is `det 𝐇°_t = 1` for
`𝐇°_t := e^{β² h(𝖢) t / 2} 𝐇_t` (`01-statements.tex:92`). -/
theorem det_leftBrownian (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (Y t ω).det = Real.exp (-(d * β ^ 2 * tensorH σS2 σΩ2 * t) / 2) :=
  by exact MatrixChaos.Provider.det_leftBrownian hd hS hΩ hne hG β hY

end MatrixChaos
