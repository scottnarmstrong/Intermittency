module

import MatrixChaos.Provider.itoEquation_brownianSL
public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # `itoEquation_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:89`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.5(i), `01-statements.tex:89`. -/
theorem itoEquation_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG)) :
    (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Y t)) ∧
    (∀ t i j, TendstoInMeasure P (fun n ω => stochSum 0 G Y (fun _ _ => 1) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Y t ω - 1) i j)) ∧
    (∀ t i j, TendstoInMeasure P (fun n ω => stochSum (1 / 2) G Y (fun _ _ => 1) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Y t ω - 1) i j)) ∧
    ∀ Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, (∀ ω, Continuous fun t => Z t ω) →
      (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Z t)) →
      (∀ t i j, TendstoInMeasure P (fun n ω => stochSum 0 G Z (fun _ _ => 1) 0 t (2 ^ n) ω i j) atTop
        (fun ω => (Z t ω - 1) i j)) →
      ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω :=
  by exact MatrixChaos.Provider.itoEquation_brownianSL hd hG hY

end MatrixChaos
