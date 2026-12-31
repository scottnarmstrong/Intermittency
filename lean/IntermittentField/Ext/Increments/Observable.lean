module

public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Root.Defs.Measurability
import IntermittentField.Exponents.Dimension.Cells

/-! Continuity and measurability of spatial increment averages before annealing. -/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- On the fixed averaging cube, the spatial increment average is measurable in the sample
and continuous in the slope and displacement whenever the sample field is jointly continuous. -/
theorem inc_observable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {U : Ω → Vec d → Vec d → ℝ}
    (hU : Measurable (fun z : Ω × Vec d × Vec d ↦ U z.1 z.2.1 z.2.2))
    (hUc : ∀ ω, Continuous (fun z : Vec d × Vec d ↦ U ω z.1 z.2)) {p : ℝ} (hp : 0 ≤ p) :
    let F (ω : Ω) (e z : Vec d) := volumeAverage (cube 0 (-2)) (fun x ↦ |U ω e (x + z) - U ω e x| ^ p)
    Measurable (fun z : Ω × Vec d × Vec d ↦ F z.1 z.2.1 z.2.2) ∧
      (∀ ω, Continuous (fun z : Vec d × Vec d ↦ F ω z.1 z.2)) := by
  intro F
  let D := cube (0 : Vec d) (-2)
  have hD := cube_isDomain (0 : Vec d) (-2)
  have hfin : volume D < ⊤ := hD.2.1.measure_lt_top
  constructor
  · apply Weighted.measurable_volumeAverage_of_continuous hD.1.measurableSet hfin.ne
    · intro z
      exact ((((hUc z.1).comp (continuous_const.prodMk (continuous_id.add continuous_const))).sub
        ((hUc z.1).comp (continuous_const.prodMk continuous_id))).abs).rpow_const (fun _ ↦ Or.inr hp)
    · intro x _
      have h₁ : Measurable (fun z : Ω × Vec d × Vec d ↦ U z.1 z.2.1 (x + z.2.2)) :=
        hU.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (measurable_const.add (measurable_snd.comp measurable_snd))))
      have h₂ : Measurable (fun z : Ω × Vec d × Vec d ↦ U z.1 z.2.1 x) :=
        hU.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_const))
      have h₃ : Measurable (fun z : Ω × Vec d × Vec d ↦ |U z.1 z.2.1 (x + z.2.2) - U z.1 z.2.1 x|) :=
        continuous_abs.measurable.comp (h₁.sub h₂)
      exact h₃.pow_const _
  · intro ω
    let A (z : Vec d × Vec d) (x : Vec d) := |U ω z.1 (x + z.2) - U ω z.1 x| ^ p
    have hc : Continuous (Function.uncurry A) := by
      exact ((((hUc ω).comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.add (continuous_snd.comp continuous_fst)))).sub
        ((hUc ω).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).abs).rpow_const
        (fun _ ↦ Or.inr hp)
    have hK : IsCompact (closure D) := by
      change IsCompact (closure (cube (0 : Vec d) (-2)))
      rw [Dimension.closure_cube_eq]
      exact isCompact_closedBall _ _
    let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
    change Continuous (fun z ↦ (volume D).toReal⁻¹ * ∫ x in D, A z x)
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun z ↦ ?_)
    obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds z
    obtain ⟨C, hC⟩ := (hKc.prod hK).bddAbove_image hc.norm.continuousOn
    apply continuousAt_of_dominated (F := A) (bound := fun _ ↦ C)
    · exact Eventually.of_forall fun w ↦
        (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [hKn] with w hw
      filter_upwards [ae_restrict_mem hD.1.measurableSet] with x hx
      exact hC (Set.mem_image_of_mem _ (Set.mk_mem_prod hw (subset_closure hx)))
    · exact integrable_const _
    · exact Eventually.of_forall fun x ↦ (hc.comp (continuous_id.prodMk continuous_const)).continuousAt

end IntermittentField
