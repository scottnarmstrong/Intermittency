module

import MatrixChaos.Provider.pathwiseUnique_gramEquation
public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.IsSlBrownian

/-! # `pathwiseUnique_gramEquation`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:194-199`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.11, `01-statements.tex:197`: pathwise uniqueness in `Sym₊₊(d)` for (e.gram). -/
theorem pathwiseUnique_gramEquation (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    {S : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hS : IsSlBrownian P S σS2 0)
    (hSa : ∀ t, StronglyMeasurable[𝓕 t] (S t))
    (hSi : ∀ t, Indep (⨆ s, MeasurableSpace.comap (fun ω => S (t + s) ω - S t ω) inferInstance) (𝓕 t) P)
    (β : ℝ) (R R' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    let IsSol : (ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) → Prop := fun R =>
      (∀ ω, Continuous fun t => R t ω) ∧ (∀ t ω, (R t ω).PosDef) ∧ (∀ t, StronglyMeasurable[𝓕 t] (R t)) ∧
      ∀ t i j, TendstoInMeasure P
        (fun n ω => stochSum 0 S (fun u ω => (2 * β) • CFC.sqrt (R u ω)) (fun u ω => CFC.sqrt (R u ω))
          0 t (2 ^ n) ω i j) atTop (fun ω => (R t ω - 1) i j)
    IsSol R → IsSol R' → ∀ᵐ ω ∂P, ∀ t, R t ω = R' t ω :=
  by exact MatrixChaos.Provider.pathwiseUnique_gramEquation 𝓕 hS hSa hSi β R R'

end MatrixChaos
