module

public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The uniform mixture over a finite set of cells (09:6)

For a finite set `T` of indices and a probability measure `P`, `zllnMix T P` is the law of `(y, ω)`
with `y` uniform in `T` and `ω ~ P` independent: the average over `y ∈ T` of the laws of `(y, ω)`.
The cell average of a family `f y` is the conditional expectation of `f` on `zllnMix T P` given `ω`
(`zllnMix_lintegral`), which is how the `L²` statements of Corollary 3.12(a) are transferred.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IntermittentField

variable {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Ω]

/-- The law of `(y, ω)` with `y` uniform in the finite set `T` and `ω ~ P` independent. -/
@[expose] noncomputable def zllnMix (T : Finset ι) (P : Measure Ω) : Measure (ι × Ω) :=
  Measure.sum fun y : T ↦ ((T.card : ℝ≥0∞)⁻¹) • Measure.map (Prod.mk (y : ι)) P

/-- The integral against the mixture is the average of the integrals of the slices. -/
theorem zllnMix_lintegral (T : Finset ι) (P : Measure Ω) (f : ι × Ω → ℝ≥0∞) :
    ∫⁻ p, f p ∂zllnMix T P = (T.card : ℝ≥0∞)⁻¹ * ∑ y ∈ T, ∫⁻ ω, f (y, ω) ∂P := by
  have h : ∀ y : T, ∫⁻ p, f p ∂(((T.card : ℝ≥0∞)⁻¹) • Measure.map (Prod.mk (y : ι)) P) =
      (T.card : ℝ≥0∞)⁻¹ * ∫⁻ ω, f (y, ω) ∂P := fun y ↦ by
    rw [lintegral_smul_measure, (measurableEmbedding_prodMk_left (y : ι)).lintegral_map, smul_eq_mul]
  rw [zllnMix, lintegral_sum_measure, tsum_fintype]
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_coe_sort T fun y ↦ ∫⁻ ω, f (y, ω) ∂P]

theorem zllnMix_isProbabilityMeasure (T : Finset ι) (hT : T.Nonempty) (P : Measure Ω)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (zllnMix T P) := by
  refine ⟨?_⟩
  have h := zllnMix_lintegral T P (fun _ ↦ 1)
  simp only [lintegral_const, measure_univ, mul_one, Finset.sum_const, nsmul_eq_mul] at h
  rw [one_mul] at h
  rw [h]
  have h1 : (T.card : ℝ≥0∞) ≠ 0 := by simpa using hT.card_pos.ne'
  exact ENNReal.inv_mul_cancel h1 (ENNReal.natCast_ne_top _)

/-- A function whose slices over `T` are a.e. measurable is a.e. measurable for the mixture. -/
theorem zllnMix_aemeasurable {β : Type*} [MeasurableSpace β] (T : Finset ι) (P : Measure Ω)
    {f : ι × Ω → β} (hf : ∀ y ∈ T, AEMeasurable (fun ω ↦ f (y, ω)) P) :
    AEMeasurable f (zllnMix T P) :=
  aemeasurable_sum_measure_iff.2 fun y ↦
    ((measurableEmbedding_prodMk_left (y : ι)).aemeasurable_map_iff.2 (hf y y.2)).smul_measure _

/-- The first coordinate of the mixture lies in `T` almost surely. -/
theorem zllnMix_ae_mem (T : Finset ι) (P : Measure Ω) :
    ∀ᵐ p ∂zllnMix T P, p.1 ∈ T :=
  Measure.ae_sum_iff.2 fun y ↦ by
    refine Measure.ae_smul_measure ?_ _
    rw [ae_map_iff measurable_prodMk_left.aemeasurable]
    · exact ae_of_all _ fun ω ↦ y.2
    · exact (T.measurableSet.preimage measurable_fst)

end IntermittentField
