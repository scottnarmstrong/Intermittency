module

public import AZCondensed.Frozen.Defs.firstCoordVec
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average

/-! # `kappa` (Definition 3.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `κ_{d,p} = ∫_{S^{d-1}} |θ₁|^p dσ_S(θ)`, `σ_S` the uniform probability measure on the unit sphere (Definition 3.1). -/
def kappa (d : ℕ) (p : ℝ) : ℝ :=
  ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    |vecDot θ.1.ofLp (firstCoordVec d)| ^ p ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

end

end AZCondensed
