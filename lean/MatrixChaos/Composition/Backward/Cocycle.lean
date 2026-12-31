module

public import MatrixChaos.Composition.Backward.Limit
import MatrixChaos.Composition.Backward.Adapted
import MatrixChaos.Composition.Backward.Join
import MatrixChaos.Composition.Backward.SplitMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! The backward cocycle follows by joining partitions and freezing the later position. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : ℝ≥0 → ℝ} {s r t : ℝ≥0}

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)




end MatrixChaos
