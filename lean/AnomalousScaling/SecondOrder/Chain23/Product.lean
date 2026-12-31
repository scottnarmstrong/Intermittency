module

public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product integration of cell observations

The integrands in the chain estimate are measured on the environment and
the uniform cell choice. Sectionwise almost-everywhere measurability suffices
because the cell index is countable.
-/

public section

open MeasureTheory

namespace AnomalousScaling.SecondOrder

/-- Almost-everywhere measurability on the environment–cell product. -/
theorem so_aemeasurable_countable_cells {Ω ι E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    [MeasurableSpace E] {μ : Measure Ω} {ν : Measure ι} [SFinite ν]
    {f : Ω × ι → E} (hf : ∀ i, AEMeasurable (fun ω ↦ f (ω, i)) μ) :
    AEMeasurable f (μ.prod ν) := by
  let g (z : Ω × ι) := (hf z.2).mk (fun ω ↦ f (ω, z.2)) z.1
  have hg : Measurable g := measurable_from_prod_countable_left fun i ↦ (hf i).measurable_mk
  have he : ∀ᵐ ω ∂μ, ∀ i, f (ω, i) = g (ω, i) := ae_all_iff.2 fun i ↦ (hf i).ae_eq_mk
  exact ⟨g, hg, ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae he).mono fun z hz ↦ hz z.2⟩

end AnomalousScaling.SecondOrder
