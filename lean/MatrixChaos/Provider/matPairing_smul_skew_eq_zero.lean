module

public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.IsRandomDistribution

/-! Proof of `MatrixChaos.matPairing_smul_skew_eq_zero`. -/

public section

open Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem matPairing_smul_skew_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (_hμ : IsRandomDistribution μ)
    (hsym : ∀ ω Φ, matPairing Φ (μ ω) = matPairing (fun i j => Φ j i) (μ ω))
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : Jᵀ = -J) (ω : Ω) :
    matPairing (fun i j => J i j • φ) (μ ω) = 0 := by
  have hJ' : ∀ i j, J j i = -J i j := fun i j => congrFun (congrFun hJ i) j
  have h : matPairing (fun i j => J j i • φ) (μ ω) = -matPairing (fun i j => J i j • φ) (μ ω) := by
    have hΦ : (fun i j => J j i • φ) = fun i j => -(J i j • φ) := by
      funext i j
      rw [hJ' i j, neg_smul]
    rw [hΦ]
    simp only [matPairing, map_neg, Matrix.neg_apply, Finset.sum_neg_distrib]
  have := (hsym ω fun i j => J i j • φ).trans h
  linarith

end MatrixChaos.Provider
