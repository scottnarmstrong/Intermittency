module

public import AnomalousScaling.Frozen.Defs.completion
public import AnomalousScaling.Prelim.Shared.ShellSigma
public import Mathlib.MeasureTheory.Measure.Prod
import AnomalousScaling.Root.Threshold.Copies
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Resampling groups of shells

Replacing the shells of a set of scales `S` by those of an independent sample preserves the law
(`measurePreserving_replaceShells`). The two uses in AZ Step 1 of the proof of Theorem
`t.decoupling` (`sections/13-first-order.tex:527-541`): a completed `σ`-algebra of the shells in
`S` does not see the other shells, and the average over the resampled shells is a function of the
shells which are kept.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The sample with the shells of scales in `S` taken from `x.2` and the others from `x.1`. -/
@[expose] noncomputable def decMerge (S : Set ℤ) [DecidablePred (· ∈ S)]
    (x : (ℤ → ShellField d) × (ℤ → ShellField d)) : ℤ → ShellField d :=
  fun k ↦ if k ∈ S then x.2 k else x.1 k

theorem measurePreserving_decMerge (M : ABKModel d) (S : Set ℤ) [DecidablePred (· ∈ S)] :
    MeasurePreserving (decMerge S) (M.P.toMeasure.prod M.P.toMeasure) M.P.toMeasure :=
  AnomalousScaling.Root.measurePreserving_replaceShells M S

/-- A `σ(j_k : k ∈ S)`-measurable function depends only on the shells in `S`. -/
theorem dec_eq_of_measurable_shellsSigma {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] {S : Set ℤ} {f : (ℤ → ShellField d) → β}
    (hf : Measurable[shellsSigma d S] f)
    {ω ω' : ℤ → ShellField d} (h : ∀ k ∈ S, ω k = ω' k) : f ω = f ω' := by
  have hle : shellsSigma d S ≤ MeasurableSpace.comap
      (fun (η : ℤ → ShellField d) (k : S) ↦ η k) inferInstance := by
    refine iSup₂_le fun k hk ↦ ?_
    rw [show (fun η : ℤ → ShellField d ↦ η k) =
      (fun v : S → ShellField d ↦ v ⟨k, hk⟩) ∘ fun η (k : S) ↦ η k from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  obtain ⟨t, -, ht⟩ := hle _ (hf (measurableSet_singleton (f ω)))
  have h' : (fun k : S ↦ ω' k) = fun k : S ↦ ω k := funext fun k ↦ (h k k.2).symm
  have hω : ω ∈ (fun (η : ℤ → ShellField d) (k : S) ↦ η k) ⁻¹' t := by
    rw [ht]
    exact rfl
  have hω' : ω' ∈ (fun (η : ℤ → ShellField d) (k : S) ↦ η k) ⁻¹' t := by
    rw [Set.mem_preimage, h']
    exact hω
  rw [ht] at hω'
  exact (Set.mem_singleton_iff.1 hω').symm

/-- A function measurable for the completion of `σ(j_k : k ∈ S)` does not see the shells outside
`S`: here those outside `S` are taken from an independent sample. -/
theorem ae_comp_decMerge_eq {β : Type*} [MeasurableSpace β] [MeasurableSpace.CountablySeparated β]
    (M : ABKModel d) (S : Set ℤ) [DecidablePred (· ∈ S)] {f : (ℤ → ShellField d) → β}
    (hf : Measurable[completion M.P.toMeasure (shellsSigma d S)] f) :
    ∀ᵐ x ∂M.P.toMeasure.prod M.P.toMeasure, f (decMerge Sᶜ x) = f x.1 := by
  have hq := (measurePreserving_decMerge M Sᶜ).quasiMeasurePreserving
  have hfst : Measure.QuasiMeasurePreserving Prod.fst
      (M.P.toMeasure.prod M.P.toMeasure) M.P.toMeasure := Measure.quasiMeasurePreserving_fst
  have hset : ∀ s : Set β, MeasurableSet s →
      ∀ᵐ x ∂M.P.toMeasure.prod M.P.toMeasure, f (decMerge Sᶜ x) ∈ s ↔ f x.1 ∈ s := by
    intro s hs
    have hG : completion M.P.toMeasure (shellsSigma d S) ≤
        eventuallyMeasurableSpace (shellsSigma d S) (ae M.P.toMeasure) :=
      sup_le le_eventuallyMeasurableSpace (MeasurableSpace.generateFrom_le fun _ hu ↦
        ⟨∅, @MeasurableSet.empty _ (shellsSigma d S), ae_eq_empty.2 hu⟩)
    obtain ⟨t, ht, hst⟩ := hG _ (hf hs)
    filter_upwards [hq.ae hst.mem_iff, hfst.ae hst.mem_iff] with x h1 h2
    have h3 : decMerge Sᶜ x ∈ t ↔ x.1 ∈ t := by
      let : MeasurableSpace (ℤ → ShellField d) := shellsSigma d S
      exact iff_of_eq (dec_eq_of_measurable_shellsSigma (S := S) (measurableSet_setOfPred.1 ht)
        (ω := decMerge Sᶜ x) (ω' := x.1) fun k hk ↦ by simp [decMerge, hk])
    exact h1.trans (h3.trans h2.symm)
  obtain ⟨s, hs, hsep⟩ := exists_seq_separating β MeasurableSet.empty Set.univ
  filter_upwards [ae_all_iff.2 fun q ↦ hset (s q) (hs q)] with x hx
  exact hsep _ trivial _ trivial fun q ↦ hx q

/-- The merged sample is measurable for `σ(j_k : k ∈ S)` in the first variable. -/
theorem measurable_decMerge_prod (S : Set ℤ) [DecidablePred (· ∈ S)] :
    @Measurable _ _ (@Prod.instMeasurableSpace _ _ (shellsSigma d S) MeasurableSpace.pi)
      MeasurableSpace.pi
      fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ decMerge Sᶜ x := by
  let : MeasurableSpace (ℤ → ShellField d) := shellsSigma d S
  refine @Measurable.of_eval _ _ _ (@Prod.instMeasurableSpace _ _ (shellsSigma d S)
    MeasurableSpace.pi) _ _ fun k ↦ ?_
  by_cases hk : k ∈ S
  · have hk' : k ∉ Sᶜ := not_not.2 hk
    simp only [decMerge, ite_eq_right hk']
    have h1 : Measurable[shellsSigma d S] fun ω : ℤ → ShellField d ↦ ω k :=
      Measurable.of_comap_le (comap_le_shellsSigma hk)
    exact h1.comp measurable_fst
  · have hk' : k ∈ Sᶜ := hk
    simp only [decMerge, ite_eq_left hk']
    exact (@measurable_pi_apply ℤ (fun _ ↦ ShellField d) _ k).comp
      (@measurable_snd _ _ (shellsSigma d S) MeasurableSpace.pi)

/-- The average over the shells outside `S` of a measurable function is a function of the shells
in `S`. -/
theorem stronglyMeasurable_integral_decMerge (M : ABKModel d) (S : Set ℤ)
    [DecidablePred (· ∈ S)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℤ → ShellField d) → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable[shellsSigma d S]
      fun ω ↦ ∫ ω', f (decMerge Sᶜ (ω, ω')) ∂M.P.toMeasure :=
  @StronglyMeasurable.integral_prod_right' _ _ _ (shellsSigma d S) MeasurableSpace.pi
    M.P.toMeasure _ _ _ _ (hf.comp_measurable (measurable_decMerge_prod S))

end AnomalousScaling.FirstOrder
