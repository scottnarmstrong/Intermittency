module

import MatrixChaos.Provider.itoEquation_leftBrownian
public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorH

/-! # `itoEquation_leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:95`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.5(iii), `01-statements.tex:95`. -/
theorem itoEquation_leftBrownian (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Y t)) ∧
    (∀ t i j, TendstoInMeasure P
      (fun n ω => stochSum 0 (fun t ω => β • G t ω) (fun _ _ => 1) Y 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Y t ω - 1) i j)) ∧
    (∀ t i j, TendstoInMeasure P
      (fun n ω => stochSum (1 / 2) (fun t ω => β • G t ω) (fun _ _ => 1)
        (fun t ω => Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) • Y t ω) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) • Y t ω - 1) i j)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) • Y t ω).det = 1) ∧
    ∀ Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, (∀ ω, Continuous fun t => Z t ω) →
      (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Z t)) →
      (∀ t i j, TendstoInMeasure P
        (fun n ω => stochSum 0 (fun t ω => β • G t ω) (fun _ _ => 1) Z 0 t (2 ^ n) ω i j) atTop
        (fun ω => (Z t ω - 1) i j)) →
      ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω :=
  by exact MatrixChaos.Provider.itoEquation_leftBrownian hd hS hΩ hne hG β hY

end MatrixChaos
