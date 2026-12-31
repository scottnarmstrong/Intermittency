module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Frozen.neZero_of_model
import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.FarEvent
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Locality

/-! # Independence of windows of several scales (Section 14.1, Step 2b)

Source: `sections/14b-one.tex:64`. The `σ`-algebras `𝓕_{≤w_i}(U_i)` of sets whose distances are at
least `√d 3^w`, `w` the smaller of the two scales, are independent: the shell `k` is read only on the
sets with `w_i ≥ k`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.OrderTilt QuenchedIntermittency.OrderTiltEvent

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

private theorem indep_completion_shellObs {γ cstar : ℝ} (M : ABKModel d)
    (hM : IsShellModel M γ cstar) {A B : ℤ → Set (Vec d)} (hA : ∀ k, MeasurableSet (A k))
    (hB : ∀ k, MeasurableSet (B k))
    (hAB : ∀ k, ∀ x ∈ A k, ∀ y ∈ B k, Real.sqrt d * 3 ^ k ≤ vecNorm (x - y)) :
    Indep (completion M.P.toMeasure (shellObs A)) (completion M.P.toMeasure (shellObs B))
      M.P.toMeasure := by
  have := neZero_of_model M
  have h := indep_shellObs_shellTilt cstar (hM.2.1 ▸ (Disorder.cstar_characterization M).1) M hM 0 0 ∅ 0
    hA hB hAB (by simp)
  simpa [shellTilt] using h

/-- **Independence of the windows.** -/
theorem iIndep_sigmaLE {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar) {ι : Type*}
    (w : ι → ℤ) (U : ι → Set (Vec d)) (hU : ∀ i, MeasurableSet (U i))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j,
      Real.sqrt d * (3 : ℝ) ^ min (w i) (w j) ≤ vecNorm (x - y)) :
    iIndep (fun i ↦ sigmaLE M (w i) (U i)) M.P.toMeasure := by
  classical
  let A (i : ι) (k : ℤ) : Set (Vec d) := if k ≤ w i then U i else ∅
  have hA (i : ι) (k : ℤ) : MeasurableSet (A i k) := by
    unfold A; split_ifs; exacts [hU i, .empty]
  have hle (i : ι) (B : ℤ → Set (Vec d)) (hB : ∀ k, A i k ⊆ B k) :
      sigmaLE M (w i) (U i) ≤ completion M.P.toMeasure (shellObs B) :=
    QuenchedIntermittency.OrderLowerCopy.sigmaLE_le_completion_shellObs M fun k hk ↦ by
      have h := hB k
      simpa only [A, ite_eq_left hk] using h
  rw [iIndep_iff]
  intro s f hf
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hi,
      ← ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
    refine (Indep_iff _ _ _).1 (indep_completion_shellObs M hM (hA i)
      (B := fun k ↦ ⋃ j ∈ s, A j k) (fun k ↦ s.measurableSet_biUnion fun j _ ↦ hA j k) ?_) _ _
      (hle i _ (fun _ ↦ subset_rfl) _ (hf i (Finset.mem_insert_self _ _))) ?_
    · intro k x hx y hy
      obtain ⟨j, hj, hy⟩ := Set.mem_iUnion₂.1 hy
      unfold A at hx hy
      split_ifs at hx hy with h1 h2
      · refine le_trans ?_ (hsep i j (fun e ↦ hi (e ▸ hj)) x hx y hy)
        gcongr
        exacts [by norm_num, le_min h1 h2]
      all_goals simp_all
    · refine @Finset.measurableSet_biInter _ _ (completion M.P.toMeasure _) _ s fun j hj ↦ ?_
      exact hle j _ (fun k ↦ Set.subset_biUnion_of_mem (u := fun j ↦ A j k) hj) _
        (hf j (Finset.mem_insert_of_mem hj))

end ScalarMultifractal.One.Blocks
