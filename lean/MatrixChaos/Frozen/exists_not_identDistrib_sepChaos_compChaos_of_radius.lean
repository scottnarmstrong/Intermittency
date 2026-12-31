module

import MatrixChaos.Provider.exists_not_identDistrib_sepChaos_compChaos_of_radius
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2Radius
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.testMatrix

/-! # `exists_not_identDistrib_sepChaos_compChaos_of_radius`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:483`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Theorem 5.1(iii) for the last sentence of (i): the statement of
`exists_not_identDistrib_sepChaos_compChaos` holds if, in (K2), `φ` is supported in a ball
`B(0, R)` of any radius `R < ∞`. -/
theorem exists_not_identDistrib_sepChaos_compChaos_of_radius (hd : 2 ≤ d) {β : ℝ} (hβ : β ≠ 0)
    (R : ℝ) {k₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2Radius k₀ 1 φ₀ R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E')
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hQ : IsIsotropicDivFreeCov Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : IsCompNoise P' W Q)
    {φ : ℝ≥0 → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : IsCompFlow P' W (fun _ => β ^ 2) φ) :
    (∀ t : ℝ≥0, 0 < t → ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => funPairing (testMatrix Φ) (E' t ω))
        (fun ω' => funPairing (testMatrix Φ) (compE φ 0 t ω')) P P') ∧
    (β ^ 2 < d →
      ∀ M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (Matrix (Fin d) (Fin d) ℝ) ⊤, IsSepChaosLimit hX β M →
      ∀ Mc : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (Matrix (Fin d) (Fin d) ℝ) ⊤, IsCompLimit P' φ Mc →
      ∃ Φ : Fin d → Fin d →
          TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
        ¬ IdentDistrib (fun ω => matPairing Φ (M ω)) (fun ω' => matPairing Φ (Mc ω')) P P') :=
  by exact MatrixChaos.Provider.exists_not_identDistrib_sepChaos_compChaos_of_radius hd hβ R hk₀ hX hE' hQ hW hφ

end MatrixChaos
