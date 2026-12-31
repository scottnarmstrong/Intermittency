module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! # Observables of an independent random element and the past -/

public section

open MeasureTheory ProbabilityTheory Set Filter

namespace MatrixChaos.Lengths

/-- An observable of a past state and an independent input is independent of the past
when its law with the state held fixed is almost surely constant. -/
theorem hasLaw_indep_of_sections {Ω X Y : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {ν : Measure Y} {A : Ω → X} {f : Ω × X → Y}
    (hm : m ≤ mΩ) (hA : Measurable A)
    (hInd : Indep (MeasurableSpace.comap A inferInstance) m P)
    (hf : @Measurable (Ω × X) Y (@Prod.instMeasurableSpace Ω X m _) _ f)
    (hLaw : ∀ᵐ ω ∂P, HasLaw (fun x => f (ω, x)) ν (P.map A)) :
    HasLaw (fun ω => f (ω, A ω)) ν P ∧
      Indep (MeasurableSpace.comap (fun ω => f (ω, A ω)) inferInstance) m P := by
  let idPast : Ω → Ω := id
  have hid : @Measurable Ω Ω mΩ m idPast := fun _ hs => hm _ hs
  have hIA : @IndepFun Ω Ω X mΩ m _ idPast A (μ := P) := by
    simpa only [IndepFun, Kernel.IndepFun, Indep, idPast, MeasurableSpace.comap_id] using hInd.symm
  have hid₀ : @AEMeasurable Ω Ω m mΩ idPast P := @Measurable.aemeasurable Ω Ω mΩ m _ P hid
  have hmap := IndepFun.map_prod_eq_prod_map_map hid₀ hA.aemeasurable hIA
  have hZ : Measurable (fun ω => f (ω, A ω)) := hf.comp (hid.prodMk hA)
  have hrect (s : Set Y) (t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet[m] t) :
      P ((fun ω => f (ω, A ω)) ⁻¹' s ∩ t) = ν s * P t := by
    let V : Set (Ω × X) := f ⁻¹' s ∩ Prod.fst ⁻¹' t
    have hV : @MeasurableSet (Ω × X) (@Prod.instMeasurableSpace Ω X m _) V :=
      (hf hs).inter (measurable_fst ht)
    change P ((fun ω => (idPast ω, A ω)) ⁻¹' V) = _
    rw [← Measure.map_apply (hid.prodMk hA) hV, hmap, @Measure.prod_apply Ω X m _ _ _ _ _ hV,
      @lintegral_map' Ω Ω mΩ m P _ idPast
        (@Measurable.aemeasurable Ω _ m _ _ _
          (@measurable_measure_prodMk_left Ω X m _ _ _ _ hV)) hid₀]
    calc
      _ = ∫⁻ ω, t.indicator (fun _ => ν s) ω ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hLaw] with ω hω
        by_cases h : ω ∈ t
        · rw [indicator_of_mem h, ← hω.map_eq,
            Measure.map_apply_of_aemeasurable hω.aemeasurable hs]
          congr 1
          ext x
          simp [V, h, idPast]
        · rw [indicator_of_notMem h]
          have he : Prod.mk (idPast ω) ⁻¹' V = ∅ := by
            ext x
            simp [V, h, idPast]
          rw [he, measure_empty]
      _ = _ := by rw [lintegral_indicator (hm _ ht), lintegral_const, Measure.restrict_apply_univ]
  have hZLaw : HasLaw (fun ω => f (ω, A ω)) ν P := by
    refine ⟨hZ.aemeasurable, Measure.ext fun s hs => ?_⟩
    simpa only [Measure.map_apply hZ hs, inter_univ, measure_univ, mul_one] using
      hrect s univ hs MeasurableSet.univ
  refine ⟨hZLaw, ?_⟩
  have hZi : @IndepFun Ω Y Ω mΩ _ m (fun ω => f (ω, A ω)) idPast (μ := P) := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro s t hs ht
    change P ((fun ω => f (ω, A ω)) ⁻¹' s ∩ t) =
      P ((fun ω => f (ω, A ω)) ⁻¹' s) * P t
    rw [hrect s t hs ht, ← Measure.map_apply hZ hs, hZLaw.map_eq]
  simpa only [IndepFun, Kernel.IndepFun, Indep, idPast, MeasurableSpace.comap_id] using hZi

end MatrixChaos.Lengths
