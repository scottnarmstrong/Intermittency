module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import SpontaneousStochasticity.Viscous.Assembly.ProbabilityBorel
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.PiNat

/-! # A standard Borel structure on probability laws over a Polish space -/

public section

namespace SpontaneousStochasticity.Viscous

open Filter MeasureTheory Set TopologicalSpace unitInterval
open scoped ENNReal Topology

private theorem probabilityGiry_eq_weakBorel {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) = borel (ProbabilityMeasure X) := by
  let giry : MeasurableSpace (ProbabilityMeasure X) := inferInstance
  have heval : @Measurable _ _ (borel (ProbabilityMeasure X)) giry id := by
    let : MeasurableSpace (ProbabilityMeasure X) := borel (ProbabilityMeasure X)
    have : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
    have : ∀ a : ProbabilityMeasure X, IsProbabilityMeasure a.toMeasure :=
      fun a => a.2
    refine Measurable.subtype_mk (f := ProbabilityMeasure.toMeasure) ?_
    have hgen : (inferInstance : MeasurableSpace X) =
        MeasurableSpace.generateFrom {s | IsOpen s} := BorelSpace.measurable_eq
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen isPiSystem_isOpen
    intro G hG
    have hl : LowerSemicontinuous (fun P : ProbabilityMeasure X => P.toMeasure G) :=
      lowerSemicontinuous_iff_le_liminf.mpr fun P =>
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hG
    exact hl.measurable
  have hweak : @Measurable _ _ giry (borel (ProbabilityMeasure X)) id :=
    measurable_probabilityMeasure_weakBorel measurable_id
  exact le_antisymm (by simpa only [MeasurableSpace.comap_id] using heval.comap_le)
    (by simpa only [MeasurableSpace.comap_id] using hweak.comap_le)

private noncomputable def probabilityMeasure_rangeEquiv {X H : Type*}
    [MeasurableSpace X] [MeasurableSpace H] {e : X → H} (he : MeasurableEmbedding e) :
    ProbabilityMeasure X ≃ᵐ {μ : ProbabilityMeasure H | μ.toMeasure (range e) = 1} where
  toFun P := ⟨P.map e, by
    change (P.toMeasure.map e) (range e) = 1
    rw [he.map_apply, preimage_range]
    exact measure_univ⟩
  invFun P := ⟨P.1.toMeasure.comap e, ⟨by
    rw [he.comap_apply, image_univ]
    exact P.2⟩⟩
  left_inv P := Subtype.ext (he.comap_map P.toMeasure)
  right_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    change (P.1.toMeasure.comap e).map e = P.1.toMeasure
    rw [he.map_comap, Measure.restrict_eq_self_of_ae_mem]
    exact (mem_ae_iff.mpr ((prob_compl_eq_zero_iff he.measurableSet_range).2 P.2))
  measurable_toFun := ((Measure.measurable_map e he.measurable).comp
    measurable_subtype_coe).subtype_mk.subtype_mk
  measurable_invFun := by
    apply Measurable.subtype_mk
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [he.comap_apply]
    exact (Measure.measurable_coe (he.measurableSet_image.mpr hs)).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)

/-- The evaluation sigma algebra on probability measures over a Polish
space has a compatible Polish presentation. -/
theorem viscous_standardBorelSpace_probabilityMeasure {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    StandardBorelSpace (ProbabilityMeasure X) := by
  let := upgradeIsCompletelyMetrizable X
  obtain ⟨e, he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let H := ℕ → I
  have hb : MeasurableEmbedding e := he.continuous.measurableEmbedding he.injective
  let Y := ProbabilityMeasure H
  let := metrizableSpaceMetric Y
  have : PolishSpace Y := inferInstance
  have : BorelSpace Y := ⟨probabilityGiry_eq_weakBorel⟩
  let S : Set Y := {μ | μ.toMeasure (range e) = 1}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun
      ((Measure.measurable_coe hb.measurableSet_range).comp measurable_subtype_coe)
      measurable_const
  have : StandardBorelSpace S := hS.standardBorel
  let E : ProbabilityMeasure X ≃ᵐ S := probabilityMeasure_rangeEquiv hb
  let T := (upgradeStandardBorel S).toTopologicalSpace
  refine ⟨T.induced E, @BorelSpace.mk _ (T.induced E) _ ?_,
    @Equiv.polishSpace_induced _ _ T (upgradeStandardBorel S).toPolishSpace E.toEquiv⟩
  change (inferInstance : MeasurableSpace (ProbabilityMeasure X)) =
    @borel _ (T.induced E)
  rw [borel_comap, ← eq_borel_upgradeStandardBorel S]
  exact E.measurableEmbedding.comap_eq.symm

end SpontaneousStochasticity.Viscous
