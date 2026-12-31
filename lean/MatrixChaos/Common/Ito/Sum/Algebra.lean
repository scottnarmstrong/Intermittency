module

public import MatrixChaos.Frozen.Defs.stochSum

/-! # Algebra of the stochastic Riemann sums -/

public section
open scoped NNReal
open Matrix

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*}
  (θ : ℝ) (B Zl Zr W : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
  (a b : ℝ≥0) (N : ℕ) (ω : Ω)

/-- Transposition reverses the order of the three factors at every step. -/
theorem stochSum_transpose :
    (stochSum θ B Zl Zr a b N ω)ᵀ =
      stochSum θ (fun t ω => (B t ω)ᵀ) (fun t ω => (Zr t ω)ᵀ)
        (fun t ω => (Zl t ω)ᵀ) a b N ω := by
  simp only [stochSum, Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_smul, mul_assoc]

/-- Additivity in the left integrand. -/
theorem stochSum_add_left :
    stochSum θ B (Zl + W) Zr a b N ω =
      stochSum θ B Zl Zr a b N ω + stochSum θ B W Zr a b N ω := by
  simp only [stochSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, smul_add]
  rw [add_add_add_comm, add_mul, add_mul]

/-- Additivity in the right integrand. -/
theorem stochSum_add_right :
    stochSum θ B Zl (Zr + W) a b N ω =
      stochSum θ B Zl Zr a b N ω + stochSum θ B Zl W a b N ω := by
  simp only [stochSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, smul_add]
  rw [add_add_add_comm, mul_add]


end MatrixChaos
