module

import MatrixChaos.Provider.exists_isSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.tensorC

/-! # `exists_isSepChaosLimit`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:371`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.4(i), second sentence: if `α_β < d`, there is a random distribution `M` such that
`E[‖χ M_t - χ M‖²_{H^{-s}}] → 0` for every `χ ∈ C_c^∞(ℝ^d)` and every `s > α_β / 2`. -/
theorem exists_isSepChaosLimit (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hα : β ^ 2 * tensorC σS2 σΩ2 < d) :
    ∃ M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤, IsSepChaosLimit hX β M :=
  by exact MatrixChaos.Provider.exists_isSepChaosLimit hd hS hΩ hne hk₀ hk₀1 hX hα

end MatrixChaos
