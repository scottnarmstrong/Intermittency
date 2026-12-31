module

public import MatrixChaos.Spectra.Flow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Instances.Matrix

/-! # Regularity of the normalized flow in space -/

public section

open MeasureTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The entries of the normalized flow are smooth in space. -/
theorem contDiff_detOneFlow_apply (hE' : IsSmoothContVersion hX β E') (t : ℝ≥0) (ω : Ω)
    (i j : Fin d) : ContDiff ℝ (⊤ : ℕ∞) fun x => detOneFlow σS2 σΩ2 β E' t ω x i j :=
  contDiff_const.mul (hE'.2.1 t ω i j)

/-- The normalized flow is continuous in space. -/
theorem Spectra.continuous_detOneFlow (hE' : IsSmoothContVersion hX β E') (t : ℝ≥0) (ω : Ω) :
    Continuous (detOneFlow σS2 σΩ2 β E' t ω) :=
  continuous_matrix fun i j => (contDiff_detOneFlow_apply hE' t ω i j).continuous

end MatrixChaos
