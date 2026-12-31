module

public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import Mathlib.MeasureTheory.Covering.Besicovitch
import MatrixChaos.Common.Direction.BallRatio
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Local dimensions of a dominated measure (Lemma 5.2)

Source: `sections/05-dimension.tex:27-29`. If `ρ ≤ μ` and `μ` is locally finite, the local dimensions
of `ρ` and `μ` coincide at `ρ`-almost every point: `ρ` has a density in `[0, 1]` with respect to `μ`,
and at almost every point where the density is positive the logarithms of the ball masses differ by a
bounded amount (the Besicovitch differentiation theorem, in *Matrix multiplicative chaos*'s
`ae_localDim_withDensity`). Consequently exact dimensionality passes down to dominated measures and
up to a measure dominated by a countable sum. -/

public section

open MeasureTheory Filter Topology MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Dimension.Measures

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
  [SecondCountableTopology X] [HasBesicovitchCovering X] {ρ μ : Measure X}
  [IsLocallyFiniteMeasure μ]

/-- A measure `ρ ≤ μ` has the local dimensions of `μ` at `ρ`-almost every point. -/
theorem ae_localDim_eq_of_le (h : ρ ≤ μ) :
    ∀ᵐ x ∂ρ, lowerLocalDim ρ x = lowerLocalDim μ x ∧ upperLocalDim ρ x = upperLocalDim μ x := by
  have : IsLocallyFiniteMeasure ρ := Measure.isLocallyFiniteMeasure_of_le h
  have hρ : μ.withDensity (fun x ↦ min (ρ.rnDeriv μ x) 1) = ρ := by
    refine (withDensity_congr_ae ?_).trans
      (Measure.withDensity_rnDeriv_eq ρ μ (Measure.absolutelyContinuous_of_le h))
    filter_upwards [Measure.rnDeriv_le_one_of_le h] with x hx
    exact min_eq_left hx
  have H := Direction.ae_localDim_withDensity (μ := μ)
    ((Measure.measurable_rnDeriv ρ μ).min measurable_const) ENNReal.one_ne_top
    fun _ ↦ min_le_right _ _
  rwa [hρ] at H

/-- Exact dimensionality passes to a dominated measure. -/
theorem isExactDimensional_of_le (h : ρ ≤ μ) {s : ℝ} (hμ : IsExactDimensional μ s) :
    IsExactDimensional ρ s := by
  filter_upwards [ae_localDim_eq_of_le h, (Measure.absolutelyContinuous_of_le h).ae_le hμ]
    with x hx hs
  rwa [hx.1, hx.2]

/-- If `μ` dominates countably many exact dimensional measures of dimension `s` and is dominated by
their sum, it is exact dimensional of dimension `s`. -/
theorem isExactDimensional_of_le_sum {ι : Type*} [Countable ι] {ρ : ι → Measure X}
    (hle : ∀ i, ρ i ≤ μ) (hsum : μ ≤ Measure.sum ρ) {s : ℝ}
    (hρ : ∀ i, IsExactDimensional (ρ i) s) : IsExactDimensional μ s := by
  refine (Measure.absolutelyContinuous_of_le hsum).ae_le (Measure.ae_sum_iff.2 fun i ↦ ?_)
  filter_upwards [ae_localDim_eq_of_le (hle i), hρ i] with x hx hs
  rwa [← hx.1, ← hx.2]

end ScalarMultifractal.Dimension.Measures
