module

import MatrixChaos.Provider.exists_not_identDistrib_compLimit_of_symm
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.IsRandomDistribution
public import MatrixChaos.Frozen.Defs.matPairing

/-! # `exists_not_identDistrib_compLimit_of_symm`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:516`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Theorem 5.4(iii), consequence for the composition chaos: `M^comp` (any `γ > 0`) does not have
the law of a random distribution `μ` with values in the symmetric matrices
(`⟨Φ, μ⟩ = ⟨Φᵗ, μ⟩` for all `Φ`), on any probability space: some pairing `⟨Φ, ·⟩` has different
laws under `M^comp` and `μ`. -/
theorem exists_not_identDistrib_compLimit_of_symm (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hμ : IsRandomDistribution μ)
    (hsym : ∀ ω Φ, matPairing Φ (μ ω) = matPairing (fun i j => Φ j i) (μ ω)) :
    ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => matPairing Φ (M ω)) (fun ω' => matPairing Φ (μ ω')) P P' :=
  by exact MatrixChaos.Provider.exists_not_identDistrib_compLimit_of_symm hd hQ hW hγ hφ hM hμ hsym

end MatrixChaos
