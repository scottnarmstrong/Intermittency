module

public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Algebra.Order.Star.Real

/-! Proof of `MatrixChaos.posDef_exp_add`: Proposition 5.2, last sentence: for `β ≠ 0`, `e^{β (X₁ + X₀)}` is symmetric
and positive definite. -/

/-! The exponential of a symmetric matrix `H` is `exp (H/2)ᵀ exp (H/2)` with `exp (H/2)`
invertible, hence positive definite (`sections/11-pf-comparisons.tex:30`). -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 5.2, last sentence: for `β ≠ 0`, `e^{β (X₁ + X₀)}` is symmetric and positive
definite. -/
theorem posDef_exp_add (_hd : 2 ≤ d) {σS2 κ₀ : ℝ} (_hS : 0 < σS2) (_hκ₀ : 0 < κ₀)
    (_hG₀ : HasGaussianLaw X₀ P) (_hG₁ : HasGaussianLaw X₁ P)
    (_hc₀ : HasCov P X₀ (κ₀ • isoTensor d σS2 0)) (_hc₁ : HasCov P X₁ (κ₀ • isoTensor d σS2 0))
    (_hind : IndepFun X₀ X₁ P) (hp₀ : ∀ ω, (X₀ ω)ᵀ = X₀ ω ∧ (X₀ ω).trace = 0)
    (hp₁ : ∀ ω, (X₁ ω)ᵀ = X₁ ω ∧ (X₁ ω).trace = 0) {β : ℝ} (_hβ : β ≠ 0) (ω : Ω) :
    (NormedSpace.exp (β • (X₁ ω + X₀ ω))).PosDef := by
  -- binders of the statement, not needed: only the symmetry of `X₀ ω`, `X₁ ω` is used
  have _ : IsProbabilityMeasure P := inferInstance
  set H := β • (X₁ ω + X₀ ω) with hH
  set B := NormedSpace.exp ((2⁻¹ : ℝ) • H) with hB
  have hsymm : Hᵀ = H := by rw [hH, transpose_smul, transpose_add, (hp₀ ω).1, (hp₁ ω).1]
  have hstar : star B = B := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hB, ← exp_transpose,
      transpose_smul, hsymm]
  have hsq : NormedSpace.exp H = star B * 1 * B := by
    rw [hstar, Matrix.mul_one, hB, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  rw [hsq]
  exact (Matrix.isUnit_exp _).posDef_star_left_conjugate_iff.2 PosDef.one

end MatrixChaos.Provider
