module

import MatrixChaos.Provider.exists_gramEquation_leftBrownian
public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorC

/-! # `exists_gramEquation_leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:194-199`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.11, `01-statements.tex:194–196`: the equation of the energy, with its Brownian motion on
`𝔭`. -/
theorem exists_gramEquation_leftBrownian (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hG : IsSlBrownian P G σS2 σΩ2) {β : ℝ} (hβ : β ≠ 0)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    ∃ S : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, IsSlBrownian P S σS2 0 ∧ (∀ t ω, (S t ω)ᵀ = S t ω) ∧
      (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (S t)) ∧
      (∀ t, Indep (⨆ s, MeasurableSpace.comap (fun ω => S (t + s) ω - S t ω) inferInstance)
        (augmentedFiltration P G hG.measurable t) P) ∧
      ∀ t i j, TendstoInMeasure P
        (fun n ω => stochSum 0 S
          (fun u ω => (2 * β) • CFC.sqrt (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u)) • ((Y u ω)ᵀ * Y u ω)))
          (fun u ω => CFC.sqrt (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u)) • ((Y u ω)ᵀ * Y u ω)))
          0 t (2 ^ n) ω i j) atTop
        (fun ω => (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω) - 1) i j) :=
  by exact MatrixChaos.Provider.exists_gramEquation_leftBrownian hd hS hΩ hG hβ hY

end MatrixChaos
