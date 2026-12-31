module

public import MatrixChaos.Frozen.Defs.matPairing

/-! # Pairing with `v ⊗ e` as a combination of pairings with `v ⊗ e_j`

`⟨v ⊗ e, m⟩ = ∑_j e_j ⟨v ⊗ e_j, m⟩` for a distribution `m` (linearity in `e`).
-/

public section

open Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- The matrix test `v ⊗ e`, `(v ⊗ e)_{ij} = e_j v_i`, is linear in `e` after pairing. -/
theorem matPairing_vecTensor_eq_sum
    (m : Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤)
    (e : Fin d → ℝ) (v : Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    matPairing (fun i j => e j • v i) m =
      ∑ k, e k * matPairing (fun i j => (Pi.single k (1 : ℝ) : Fin d → ℝ) j • v i) m := by
  classical
  simp only [matPairing, map_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]

end MatrixChaos
