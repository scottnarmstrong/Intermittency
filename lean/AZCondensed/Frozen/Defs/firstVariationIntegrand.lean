module

public import AZCondensed.Frozen.Defs.tripleAverage
public import AZCondensed.Frozen.Defs.topObservationA
public import AZCondensed.Frozen.Defs.twoLevelSigma

/-! # `firstVariationIntegrand` (Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The integrand of M₁ on the nested grids, with `0 ^ 0 = 1`. -/
def firstVariationIntegrand (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n) (p : ℝ)
    (m L c : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  p * tripleAverage n m L c fun z z' y ↦
    Book.Ch02.vecNorm (topObservationA M n e' obs m L c z z' y ω) ^ (p - 2) *
      vecDot (topObservationA M n e' obs m L c z z' y ω)
        (matVecMul (matTranspose (twoLevelSigma M m L c z z' ω))
          (observationVector M n e' obs z' c y ω))

end

end AZCondensed
