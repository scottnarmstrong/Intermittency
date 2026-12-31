module

import MatrixChaos.Provider.exists_not_identDistrib_sepChaos_compChaos
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.testMatrix

/-! # `exists_not_identDistrib_sepChaos_compChaos`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:475`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Theorem 5.1(i), last sentence: let `β ≠ 0`, `γ = β²`, `(E_t)`, `M_t` the separable chaos with
covariance `Ĉ`, coupling `β` and a kernel `k₀` satisfying (K2) with `κ₀ = 1`, and `M^comp_t`,
`M^comp` as in Proposition 3.4 for the intensity `γ`. The laws of `M_t` and `M^comp_t` are
different for every `t > 0`, and if `γ < d` the laws of `M` and `M^comp` are different. -/
theorem exists_not_identDistrib_sepChaos_compChaos (hd : 2 ≤ d) {β : ℝ} (hβ : β ≠ 0)
    {k₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ₀)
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
  by exact MatrixChaos.Provider.exists_not_identDistrib_sepChaos_compChaos hd hβ hk₀ hX hE' hQ hW hφ

end MatrixChaos
