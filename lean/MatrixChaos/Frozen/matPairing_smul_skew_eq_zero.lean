module

import MatrixChaos.Provider.matPairing_smul_skew_eq_zero
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.IsRandomDistribution

/-! # `matPairing_smul_skew_eq_zero`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:516`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- Theorem 5.4(iii), first sentence: if a random distribution `μ` takes its values in the
symmetric matrices, that is `⟨Φ, μ⟩ = ⟨Φᵗ, μ⟩` for all `Φ`, then `⟨φ J, μ⟩ = 0` for all
`φ ∈ C_c^∞(ℝ^d)` and `J ∈ so(d)`. -/
theorem matPairing_smul_skew_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hμ : IsRandomDistribution μ)
    (hsym : ∀ ω Φ, matPairing Φ (μ ω) = matPairing (fun i j => Φ j i) (μ ω))
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : Jᵀ = -J) (ω : Ω) :
    matPairing (fun i j => J i j • φ) (μ ω) = 0 :=
  by exact MatrixChaos.Provider.matPairing_smul_skew_eq_zero hμ hsym φ hJ ω

end MatrixChaos
