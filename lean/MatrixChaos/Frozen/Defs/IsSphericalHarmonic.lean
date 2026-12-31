module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # `IsSphericalHarmonic`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:184`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `h` is a spherical harmonic of degree `j` on `S^{d-1}`: it agrees on the unit sphere with a
polynomial `Q` which is homogeneous of degree `j` and harmonic (`∑_i ∂_i² Q = 0`). -/
def IsSphericalHarmonic (j : ℕ) (h : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ Q : MvPolynomial (Fin d) ℝ, Q.IsHomogeneous j ∧
    ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i Q) = 0 ∧
    ∀ y : Fin d → ℝ, y ⬝ᵥ y = 1 → h y = MvPolynomial.eval y Q

end MatrixChaos
