module

import MatrixChaos.Provider.ae_eq_of_isSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1

/-! # `ae_eq_of_isSepChaosLimit`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:371`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Well-definedness of "the limit `M`" of Theorem 4.4 (not a statement of the paper): two random
distributions with the property of Theorem 4.4(i) agree almost surely. -/
theorem ae_eq_of_isSepChaosLimit (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    {M M' : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) (hM' : IsSepChaosLimit hX β M') :
    ∀ᵐ ω ∂P, M ω = M' ω :=
  by exact MatrixChaos.Provider.ae_eq_of_isSepChaosLimit hd hS hΩ hne hk₀ hk₀1 hX hM hM'

end MatrixChaos
