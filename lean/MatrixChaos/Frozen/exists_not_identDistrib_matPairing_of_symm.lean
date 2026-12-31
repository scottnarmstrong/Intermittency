module

import MatrixChaos.Provider.exists_not_identDistrib_matPairing_of_symm
public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsRandomDistribution
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.tensorC

/-! # `exists_not_identDistrib_matPairing_of_symm`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:516`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 5.4(iii), consequence for the separable chaos: in the setting of Theorem 5.4(i), `M`
does not have the law of a random distribution `μ` with values in the symmetric matrices
(`⟨Φ, μ⟩ = ⟨Φᵗ, μ⟩` for all `Φ`), on any probability space: some pairing `⟨Φ, ·⟩` has different
laws under `M` and `μ`. -/
theorem exists_not_identDistrib_matPairing_of_symm (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ₀) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hα0 : 0 < β ^ 2 * tensorC σS2 σΩ2) (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    {μ : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hμ : IsRandomDistribution μ)
    (hsym : ∀ ω Φ, matPairing Φ (μ ω) = matPairing (fun i j => Φ j i) (μ ω)) :
    ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => matPairing Φ (M ω)) (fun ω' => matPairing Φ (μ ω')) P P' :=
  by exact MatrixChaos.Provider.exists_not_identDistrib_matPairing_of_symm hd hS hΩ hne hk₀ hX hβ hα0 hα hM hμ hsym

end MatrixChaos
