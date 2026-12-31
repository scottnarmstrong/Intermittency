module

public import SpontaneousStochasticity.Reinsert.Close.Centering
import SpontaneousStochasticity.Blocksetup.PotentialRepresentatives

/-! # Measurability of a local potential modulo its additive constant -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Algsuperdiff.Section4.Support

/-- Two local representatives with the same gradient have the same
centered scalar class. The class of the centered potential is measurable
as soon as either of the two uncentered classes is measurable. -/
theorem reinsertion_centered_scalar_aemeasurable {d : ℕ} {U : Set (Vec d)}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hU : IsOpenBoundedConvexDomain U) [IsFiniteMeasure (volumeMeasureOn U)]
    (hV : (volume U).toReal ≠ 0) (v w : Ω → H1Function U)
    (hv : @AEMeasurable _ _ (borel _) _ (fun ω => (v ω).toScalarL2) μ)
    (he : ∀ᵐ ω ∂μ, (v ω).grad =ᵐ[volumeMeasureOn U] (w ω).grad) :
    @AEMeasurable _ _ (borel _) _ (fun ω => (w ω).subAverage.toScalarL2) μ := by
  let : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
  let : BorelSpace (ScalarL2 U) := ⟨rfl⟩
  have hm := subAverageValueCLM.continuous.measurable.comp_aemeasurable hv
  refine hm.congr ?_
  filter_upwards [he] with ω hw
  change subAverageValueCLM (v ω).toScalarL2 = (w ω).subAverage.toScalarL2
  rw [← (v ω).toScalarL2_subAverage_eq_subAverageValueCLM]
  apply Lp.ext
  exact (v ω).subAverage.coeFn_toScalarL2.trans
    ((reinsertion_centered_values_ae_eq hU (v ω) (w ω) hw hV).trans
      (w ω).subAverage.coeFn_toScalarL2.symm)

/-- Subtracting the local average leaves the oscillation on any
nonempty open subcube of the original window unchanged. -/
theorem reinsertion_centered_oscillation_restrict {d : ℕ} {U V : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn U)] (hV : IsOpenBoundedConvexDomain V)
    (hVU : V ⊆ U) (hv : (volume V).toReal ≠ 0) (u : H1Function U) :
    Classical.normalizedCubeOscillation V u.subAverage.toFun =
      Classical.normalizedCubeOscillation V u.toFun := by
  apply reinsertion_centered_oscillation_eq hV
    (u.subAverage.restrict hV.isOpen hVU) (u.restrict hV.isOpen hVU) _ hv
  exact Filter.Eventually.of_forall (u.grad_subAverage)

end SpontaneousStochasticity.Reinsert
