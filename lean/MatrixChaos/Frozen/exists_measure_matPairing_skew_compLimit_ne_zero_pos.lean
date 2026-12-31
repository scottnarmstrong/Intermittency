module

import MatrixChaos.Provider.exists_measure_matPairing_skew_compLimit_ne_zero_pos
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.matPairing

/-! # `exists_measure_matPairing_skew_compLimit_ne_zero_pos`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:515`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Theorem 5.4(ii): let `M^comp` be as in Proposition 3.4, with any `γ > 0`. For every nonzero
`J ∈ so(d)` there is `ζ ∈ C_c^∞(ℝ^d)` with `P(⟨ζ J, M^comp⟩ ≠ 0) > 0`. -/
theorem exists_measure_matPairing_skew_compLimit_ne_zero_pos (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M)
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : Jᵀ = -J) (hJ0 : J ≠ 0) :
    ∃ ζ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      0 < P {ω | matPairing (fun i j => J i j • ζ) (M ω) ≠ 0} :=
  by exact MatrixChaos.Provider.exists_measure_matPairing_skew_compLimit_ne_zero_pos hd hQ hW hγ hφ hM hJ hJ0

end MatrixChaos
