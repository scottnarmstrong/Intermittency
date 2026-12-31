module

public import AnomalousScaling.TwoLevel.Window.Objects
public import AnomalousScaling.TwoLevel.Defs.LinearSlope
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# The linear objects of a two-level configuration on a window

AZ `sections/09-two-levels.tex:50,55`: `ψ, ζ, ζ₁` and the linear slope `Σ^lin` of
Definition `d.two.level`(c) for a window `R(x + □_m)`, through the pullback of Lemma
`l.pre.pullback`(b). The zero-trace functions of the window are the pull-backs of those of the
environment `ω^{R,x}` at the slope `Rᵗξ`, and `Σ^lin` is conjugated by `R`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm)

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m c : ℤ} {R : Mat d}

/-- `|R A Rᵗ| = |A|`: the operator norms of `T`, `Σ`, `Σ^lin` of a window are those of the
environment `ω^{R,x}`. -/
theorem matrixOperatorNorm_conj_orthogonal (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (A : Mat d) : matrixOperatorNorm (R * A * matTranspose R) = matrixOperatorNorm A := by
  have hO : ∀ S ∈ Matrix.orthogonalGroup (Fin d) ℝ, matrixOperatorNorm S ≤ 1 := fun S hS ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ le_of_eq ?_
    rw [one_mul]
    exact vecNorm_matVecMul_orthogonal hS v.ofLp
  have hle : ∀ S ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ B : Mat d,
      matrixOperatorNorm (S * B * matTranspose S) ≤ matrixOperatorNorm B := fun S hS B ↦ by
    refine (Homogenization.Book.Ch02.matrixOperatorNorm_mul_le _ _).trans ?_
    refine (mul_le_mul (Homogenization.Book.Ch02.matrixOperatorNorm_mul_le _ _)
      (hO _ (orthogonal_transpose_mem hS))
      (Homogenization.Book.Ch02.matrixOperatorNorm_nonneg _)
      (mul_nonneg (Homogenization.Book.Ch02.matrixOperatorNorm_nonneg _)
        (Homogenization.Book.Ch02.matrixOperatorNorm_nonneg _))).trans ?_
    rw [mul_one]
    exact mul_le_of_le_one_left (Homogenization.Book.Ch02.matrixOperatorNorm_nonneg _) (hO S hS)
  refine le_antisymm (hle R hR A) ?_
  have h := hle _ (orthogonal_transpose_mem hR) (R * A * matTranspose R)
  rwa [show matTranspose (matTranspose R) = R from Matrix.transpose_transpose R,
    show matTranspose R * (R * A * matTranspose R) * R = A by
      rw [Matrix.mul_assoc R, ← Matrix.mul_assoc (matTranspose R), orthogonal_transpose_mul hR,
        Matrix.one_mul, Matrix.mul_assoc, orthogonal_transpose_mul hR, Matrix.mul_one]] at h

end AnomalousScaling.TwoLevel
