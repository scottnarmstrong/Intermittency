module

public import AnomalousScaling.FirstOrder.OneShell5.CopyLaw
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Prelim.Pullback.Independence

/-!
# Independence after completion

An upper-shell factor in the joint sample is independent of the pullback of
the completed lower-shell sigma-algebra.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root

namespace AnomalousScaling.FirstOrder

/-- Independence of the upper coordinates and copies from the lower shells,
in the form used for the conditional Hölder bound in Step 5. -/
theorem oneShell_copy_indep_lower {d : ℕ} {W : Type*} [MeasurableSpace W]
    (M : ABKModel d) (ρ : Measure W) [IsProbabilityMeasure ρ] (l : ℤ)
    {A : Type*} [MeasurableSpace A] {X : (ℤ → ShellField d) × W → A}
    (hind : Indep (MeasurableSpace.comap
      (fun (z : (ℤ → ShellField d) × W) (k : Set.Iic l) ↦ z.1 k) inferInstance)
      (MeasurableSpace.comap X inferInstance) (M.P.toMeasure.prod ρ)) :
    @Indep _ (MeasurableSpace.comap Prod.fst (sigmaLE M l Set.univ))
      (MeasurableSpace.comap X inferInstance) (copySigma M ρ) (copyLaw M ρ) := by
  let Ω := (ℤ → ShellField d) × W
  let P := M.P.toMeasure.prod ρ
  let J := fun (z : Ω) (k : Set.Iic l) ↦ z.1 k
  let G := MeasurableSpace.comap J inferInstance
  have hG : MeasurableSpace.comap Prod.fst (sigmaLE M l Set.univ) ≤ @completion Ω Prod.instMeasurableSpace P G := by
    rw [sigmaLE, completion, MeasurableSpace.comap_sup]
    refine sup_le ?_ ?_
    · refine le_trans ?_ le_sup_left
      simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      refine iSup₂_le fun k hk ↦ iSup₂_le fun y _ ↦ ?_
      exact ((ShellField.measurable_eval y).comp
        ((measurable_pi_apply (⟨k, hk⟩ : Set.Iic l)).comp (comap_measurable J))).comap_le
    · rw [MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨B, hB, rfl⟩
      have hnull : P (Prod.fst ⁻¹' B) = 0 := Measure.quasiMeasurePreserving_fst.preimage_null hB
      exact le_sup_right (b := MeasurableSpace.generateFrom {s | P s = 0}) _
        (MeasurableSpace.measurableSet_generateFrom hnull)
  have hi := indep_of_indep_of_le (indep_completion hind) hG le_sup_left
  rw [Indep_iff]
  intro s t hs ht
  exact (Indep_iff _ _ _).1 hi s t hs ht

end AnomalousScaling.FirstOrder
