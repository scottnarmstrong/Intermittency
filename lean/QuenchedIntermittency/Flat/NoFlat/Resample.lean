module

public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
import AnomalousScaling.Root.Threshold.Copies
import IntermittentField.Inviscid.Balance.LpLim.Cauchy

/-! # Independent replacement of the finite band of top shells -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

open Classical in
/-- The sample formed by taking the top shell band from the second sample and
all other shells from the first. -/
@[expose] noncomputable def qinoflat_replace (L : ℕ) (x y : ℤ → ShellField d) (k : ℤ) :
    ShellField d :=
  if k ∈ Set.Ioc (-(L : ℤ)) 0 then y k else x k

/-- All shells through the lower endpoint of the band stay fixed. -/
theorem qinoflat_replace_prefix (L : ℕ) (x y : ℤ → ShellField d) {k : ℤ} (hk : k ≤ -(L : ℤ)) :
    qinoflat_replace L x y k = x k := by
  classical
  exact ite_eq_right (fun h ↦ not_lt_of_ge hk h.1)

/-- The top-shell sum of a replaced sample is that of the independent copy. -/
theorem qinoflat_replace_topShellSum (L : ℕ) (x y : ℤ → ShellField d) :
    topShellSum L (qinoflat_replace L x y) = topShellSum L y := by
  classical
  unfold topShellSum
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' := Finset.mem_range.1 hn
  have h : -(n : ℤ) ∈ Set.Ioc (-(L : ℤ)) 0 := ⟨by omega, by omega⟩
  rw [qinoflat_replace, ite_eq_left h]

/-- Fubini and Markov for a shell band. If the bad event is null in each fibre
with bounded mean cost and almost-sure regularity, its probability is bounded
by the mean cost divided by the fibre threshold. -/
theorem qinoflat_measure_le_of_fibre (M : ABKModel d) (L : ℕ)
    {F : Set (ℤ → ShellField d)} (hF : MeasurableSet F)
    {Z : (ℤ → ShellField d) → ℝ≥0∞} (hZ : Measurable Z)
    {G : Set (ℤ → ShellField d)} (hG : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ G)
    {A : ℝ≥0∞} (hA : A ≠ 0) (hAt : A ≠ ⊤)
    (hfibre : ∀ x, (∀ᵐ y ∂M.P.toMeasure, qinoflat_replace L x y ∈ G) →
      (∫⁻ y, Z (qinoflat_replace L x y) ∂M.P.toMeasure) ≤ A →
      ∀ᵐ y ∂M.P.toMeasure, qinoflat_replace L x y ∉ F) :
    M.P.toMeasure F ≤ (∫⁻ ω, Z ω ∂M.P.toMeasure) / A := by
  classical
  let P := M.P.toMeasure
  let R := fun p : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ qinoflat_replace L p.1 p.2
  have hR : MeasurePreserving R (P.prod P) P :=
    AnomalousScaling.Root.measurePreserving_replaceShells M (Set.Ioc (-(L : ℤ)) 0)
  let m := fun x ↦ ∫⁻ y, Z (R (x, y)) ∂P
  have hmm : Measurable m := (hZ.comp hR.measurable).lintegral_prod_right'
  have hm : (∫⁻ x, m x ∂P) = ∫⁻ ω, Z ω ∂P :=
    (lintegral_prod _ (hZ.comp hR.measurable).aemeasurable).symm.trans
      (hR.lintegral_comp hZ)
  let H := {x | A < m x}
  have hH : MeasurableSet H := measurableSet_lt measurable_const hmm
  have hRG : ∀ᵐ x ∂P, ∀ᵐ y ∂P, R (x, y) ∈ G :=
    Measure.ae_ae_of_ae_prod (hR.quasiMeasurePreserving.ae hG)
  rw [← hR.measure_preimage hF.nullMeasurableSet, Measure.prod_apply (hF.preimage hR.measurable)]
  calc
    _ ≤ ∫⁻ x, H.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hRG] with x hx
      by_cases hxH : x ∈ H
      · rw [indicator_of_mem hxH]
        exact (measure_mono (subset_univ _)).trans_eq measure_univ
      · rw [indicator_of_notMem hxH]
        simpa only [P, R, Set.preimage_preimage, Set.preimage, Set.mem_ofPred_eq, not_not] using
          (ae_iff.1 (hfibre x hx (not_lt.1 hxH))).le
    _ = P H := by rw [lintegral_indicator hH, lintegral_const, Measure.restrict_apply_univ, one_mul]
    _ ≤ _ := (IntermittentField.ivbal_markov hmm hA hAt).trans_eq (congrArg (· / A) hm)

end QuenchedIntermittency.Flat
