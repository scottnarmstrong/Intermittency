module

public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Finite-dimensional vector measures have finite variation

A vector measure with values in a finite-dimensional normed space has finite total variation: it
is dominated by a combination of the total variations of its (real) coordinates, which are finite by
the Jordan decomposition.
-/

public section

open MeasureTheory Module

namespace IntermittentField

variable {X : Type*} [MeasurableSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The total variation of a vector measure with values in a finite-dimensional space is
finite. -/
theorem ivuniq_isFiniteMeasure_variation (ν : VectorMeasure X F) : IsFiniteMeasure ν.variation := by
  let b := finBasis ℝ F
  let s (i : Fin (finrank ℝ F)) : SignedMeasure X :=
    ν.mapRange (b.coord i).toContinuousLinearMap.toAddMonoidHom (b.coord i).toContinuousLinearMap.continuous
  have hfin (i) : IsFiniteMeasure (s i).variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hle : ν.variation ≤ ∑ i, ‖b i‖ₑ • (s i).variation := by
    refine VectorMeasure.variation_le_of_forall_enorm_le fun E _ ↦ ?_
    rw [Measure.finsetSum_apply]
    calc ‖ν E‖ₑ = ‖∑ i, b.coord i (ν E) • b i‖ₑ := by simp only [Basis.coord_apply, b.sum_repr]
      _ ≤ ∑ i, ‖b.coord i (ν E) • b i‖ₑ := enorm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
        rw [enorm_smul, Measure.smul_apply, mul_comm]
        exact mul_le_mul_right (VectorMeasure.enorm_measure_le_variation (s i) E) _
  have : IsFiniteMeasure (∑ i, ‖b i‖ₑ • (s i).variation) := ⟨by
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun i _ ↦
      ENNReal.mul_lt_top enorm_lt_top (measure_lt_top _ _)⟩
  exact isFiniteMeasure_of_le _ hle

end IntermittentField
