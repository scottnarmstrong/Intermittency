module

public import MatrixChaos.Frozen.Defs.crvMass
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # `μ^ε(A)` is symmetric

For a field `X` with symmetric values, `crvMass P X A ω` is a symmetric matrix: the exponential of
a symmetric matrix is symmetric and the matrix integral is entrywise. -/

public section

open MeasureTheory Matrix

namespace MatrixChaos.Comparisons

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem crvMass_transpose (P : Measure Ω) {X : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ ω x, (X ω x)ᵀ = X ω x) (A : Set (EuclideanSpace ℝ (Fin d))) (ω : Ω) :
    (crvMass P X A ω)ᵀ = crvMass P X A ω := by
  ext i j
  simp only [crvMass, transpose_apply, Matrix.smul_apply, matrixIntegral, of_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have := congrFun (congrFun (Matrix.exp_transpose (X ω x)) i) j
  simpa [hX ω x] using this.symm
end MatrixChaos.Comparisons
