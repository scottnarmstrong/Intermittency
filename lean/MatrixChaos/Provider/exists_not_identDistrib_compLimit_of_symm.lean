module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.IsRandomDistribution
public import MatrixChaos.Frozen.Defs.matPairing
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Comparisons.CompSym.NotIdentDistrib
import MatrixChaos.Frozen.matPairing_smul_skew_eq_zero

/-! Proof of `MatrixChaos.exists_not_identDistrib_compLimit_of_symm`: Theorem 5.4(iii)
(`sections/01-statements.tex:516`): `M^comp` does not have the law of a random distribution with
values in the symmetric matrices. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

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
  Comparisons.exists_not_identDistrib_compLimit_of_skew_eq_zero hd hQ hW hγ hφ hM
    (fun Φ ω' => matPairing Φ (μ ω'))
    fun ζ _ hJ ω' => MatrixChaos.matPairing_smul_skew_eq_zero hμ hsym ζ hJ ω'

end MatrixChaos.Provider
