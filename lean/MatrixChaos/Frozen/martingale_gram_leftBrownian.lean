module

import MatrixChaos.Provider.martingale_gram_leftBrownian
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.Probability.Martingale.Basic

/-! # `martingale_gram_leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:194`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.11, first sentence (`01-statements.tex:194`): for `σ_S² > 0` and `β ≠ 0`,
`P_t := e^{-c(𝖢) β² t} 𝐇_tᵗ 𝐇_t` is a martingale (entrywise, for the filtration of `𝐆` augmented by
the null sets) with values in `Sym₊₊(d)`, and `E[P_t] = Id`. Stated for every continuous version `Y`
of `𝐇`; "values in `Sym₊₊(d)`" holds almost surely for all `t`. -/
theorem martingale_gram_leftBrownian (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hG : IsSlBrownian P G σS2 σΩ2) {β : ℝ} (hβ : β ≠ 0)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    (∀ i j, Martingale
      (fun (t : ℝ≥0) ω => (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω)) i j)
      (augmentedFiltration P G hG.measurable) P) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω)).PosDef) ∧
    ∀ t : ℝ≥0, matrixIntegral P
      (fun ω => Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω)) = 1 :=
  by exact MatrixChaos.Provider.martingale_gram_leftBrownian hd hS hΩ hG hβ hY

end MatrixChaos
