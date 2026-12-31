module

import MatrixChaos.Provider.exists_not_identDistrib_matPairing_of_symPosRadon
public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsSymPosRadon
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.frob
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `exists_not_identDistrib_matPairing_of_symPosRadon`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:516`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 5.4(iii), consequence for the separable chaos, last clause: in the setting of
Theorem 5.4(i), `M` does not have the law of a random Radon measure `𝓜(dx) = Π(x) ν(dx)` with
values in `Sym₊(d)` (whose pairings `⟨Φ, 𝓜⟩ = ∫ Φ : Π dν` are random variables). -/
theorem exists_not_identDistrib_matPairing_of_symPosRadon (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ₀) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hα0 : 0 < β ^ 2 * tensorC σS2 σΩ2) (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ν : Ω' → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : ∀ ω', IsSymPosRadon (ν ω') (dens ω'))
    (hνm : ∀ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      Measurable fun ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) :
    ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => matPairing Φ (M ω))
        (fun ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) P P' :=
  by exact MatrixChaos.Provider.exists_not_identDistrib_matPairing_of_symPosRadon hd hS hΩ hne hk₀ hX hβ hα0 hα hM hν hνm

end MatrixChaos
