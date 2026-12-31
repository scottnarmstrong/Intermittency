module

public import AZCondensed.Frozen.Defs.topMeanIntegrand
public import AZCondensed.Frozen.Defs.firstVariationIntegrand
public import AZCondensed.Frozen.Defs.defectObservation

/-! # The pair difference and the two terms in the Taylor remainder bound -/

@[expose] public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AZCondensed.TwoLevel

variable {d : ℕ}

noncomputable section

/-- The upper pair observation difference `β_y = ρ_{m,L}(0,z,y)`. -/
def topObservationBeta (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (m L : ℤ) (z y : Vec d) (ω : ℤ → ShellField d) : Vec d :=
  observationVector M n e' obs 0 m y ω - topObservationW M n e' obs m L z y ω

/-- The size `Y = |ρ̃| + |β|` of the displacement and upper observation difference. -/
def topObservationRadius (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (m L c : ℤ) (z z' y : Vec d) (ω : ℤ → ShellField d) : ℝ :=
  Book.Ch02.vecNorm (matVecMul (matTranspose (freshPairMatrix M 0 z m L ω))
    (observationVector M n e' obs z L y ω - matVecMul (matTranspose (freshPairMatrix M z z' L c ω))
      (observationVector M n e' obs z' c y ω))) +
  Book.Ch02.vecNorm (topObservationBeta M n e' obs m L z y ω)

/-- The nonnegative integrand in the first term of the remainder estimate,
before multiplication by p. -/
def topDefectIntegrand (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p : ℝ) (m L c : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  tripleAverage n m L c fun z z' y ↦
    Book.Ch02.vecNorm (topObservationA M n e' obs m L c z z' y ω) ^ (p - 1) *
      Book.Ch02.vecNorm (defectObservation M n e' obs m L c z z' y ω)

/-- The nonnegative integrand in the second term of the remainder estimate,
before multiplication by p squared. -/
def topQuadraticIntegrand (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p : ℝ) (m L c : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  tripleAverage n m L c fun z z' y ↦
    let Y := topObservationRadius M n e' obs m L c z z' y ω
    (Book.Ch02.vecNorm (topObservationA M n e' obs m L c z z' y ω) + Y) ^ (p - 2) * Y ^ 2

/-- The top power integrand on the triple grid in the exact expansion. -/
def topPowerIntegrand (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p : ℝ) (m L c : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  tripleAverage n m L c fun z _ y ↦
    Book.Ch02.vecNorm (topObservationW M n e' obs m L z y ω +
      topObservationBeta M n e' obs m L z y ω) ^ p

theorem topObservationRadius_eq (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (m L c : ℤ) (z z' y : Vec d) (ω : ℤ → ShellField d) :
    topObservationRadius M n e' obs m L c z z' y ω =
      Book.Ch02.vecNorm (topObservationW M n e' obs m L z y ω -
        topObservationA M n e' obs m L c z z' y ω) +
      Book.Ch02.vecNorm (topObservationBeta M n e' obs m L z y ω) := by
  let P := (freshPairMatrix M 0 z m L ω).transpose
  let Q := (freshPairMatrix M z z' L c ω).transpose
  let η := observationVector M n e' obs z L y ω
  let η' := observationVector M n e' obs z' c y ω
  simp only [topObservationRadius, topObservationW, topObservationA, topFreshProduct,
    matTranspose, Matrix.transpose_mul]
  change Book.Ch02.vecNorm (P.mulVec (η - Q.mulVec η')) + _ =
    Book.Ch02.vecNorm (P.mulVec η - (P * Q).mulVec η') + _
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]

end

end AZCondensed.TwoLevel
