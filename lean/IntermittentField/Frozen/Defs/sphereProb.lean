module

public import SpontaneousStochasticity.Shell.Actions

/-! # `sphereProb`

Source: *The intermittent field*, `sections/01-statements.tex:206-211`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The uniform probability measure `σ` on the Euclidean unit sphere `𝕊^{d−1}` (Mathlib's surface
measure `volume.toSphere`, normalized). -/
@[expose] def sphereProb (d : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

end

end IntermittentField
