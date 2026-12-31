module

import MatrixChaos.Provider.angularGenerator_radialHarmonic
public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.angularGenerator
public import MatrixChaos.Frozen.Defs.angularEigenvalue
public import MatrixChaos.Frozen.Defs.radialHarmonic

/-! # `angularGenerator_radialHarmonic`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:184-188`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Proposition 2.10, (e.angular.eig): for real `p`, an integer `j ≥ 0` and a spherical harmonic
`h_j` of degree `j`, `g(y) := |y|^p h_j(y/|y|)` satisfies `𝓛 g = A_d(p, j) g` on
`ℝ^d \ {0}`. -/
theorem angularGenerator_radialHarmonic (hd : 2 ≤ d) (p : ℝ) {j : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : IsSphericalHarmonic j h) {y : Fin d → ℝ} (hy : y ≠ 0) :
    angularGenerator (radialHarmonic p h) y = angularEigenvalue d p j * radialHarmonic p h y :=
  by exact MatrixChaos.Provider.angularGenerator_radialHarmonic hd p hh hy

end MatrixChaos
