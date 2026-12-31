module

import MatrixChaos.Provider.identDistrib_gram_leftBrownian
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.Analysis.Matrix.Order

/-! # `identDistrib_gram_leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:194-199`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.11, `01-statements.tex:198`: the law of `(P_t)` depends on `(σ_S², σ_Ω², β)` only through
`(σ_S², β)`. -/
theorem identDistrib_gram_leftBrownian (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) {σΩ2' : ℝ} (hΩ' : 0 ≤ σΩ2')
    (hG : IsSlBrownian P G σS2 σΩ2) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ} (hG' : IsSlBrownian P' G' σS2 σΩ2') {β : ℝ} (hβ : β ≠ 0)
    {n : ℕ} (t : Fin n → ℝ≥0) :
    IdentDistrib
      (fun ω i => Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t i)) • ((leftBrownian hG β (t i) ω)ᵀ * leftBrownian hG β (t i) ω))
      (fun ω i => Real.exp (-(tensorC σS2 σΩ2' * β ^ 2 * t i)) •
        ((leftBrownian hG' β (t i) ω)ᵀ * leftBrownian hG' β (t i) ω)) P P' :=
  by exact MatrixChaos.Provider.identDistrib_gram_leftBrownian hd hS hΩ hΩ' hG hG' hβ t

end MatrixChaos
