module

public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Process.Filtration

/-! # Adapted processes with increments independent of the past have independent increments

The general (any measurable group-like target) form of `logBM_indepIncrements_of_past`, which is its case
`E = ℝ`: induction on the number of increments, peeling the last one off.
-/

public section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

theorem gram_hasIndepIncrements_of_past {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    [Sub E] [MeasurableSub₂ E] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → E}
    {𝓕 : Filtration ℝ≥0 mΩ} (hZ : ∀ t, Measurable[𝓕 t] (Z t))
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => Z t ω - Z s ω) inferInstance) (𝓕 s) P) :
    HasIndepIncrements Z P := by
  intro n times htimes
  classical
  rw [iIndepFun_iff]
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro f hf
    by_cases hS : S.Nonempty
    · let j := S.max' hS
      have hj : j ∈ S := S.max'_mem hS
      have hsplit := Finset.insert_erase hj
      have hleft : MeasurableSet[𝓕 (times j.castSucc)] (⋂ i ∈ S.erase j, f i) := by
        apply MeasurableSet.biInter (S.erase j).countable_toSet
        intro i hi
        have hmem := Finset.mem_erase.mp hi
        have hij : i < j := lt_of_le_of_ne (S.le_max' i hmem.2) hmem.1
        have htime := htimes (Fin.succ_le_castSucc_iff.mpr hij)
        have hm₁ := (hZ _).mono (𝓕.mono htime) le_rfl
        have hm₂ := (hZ (times i.castSucc)).mono
          (𝓕.mono ((htimes (Fin.castSucc_le_succ i)).trans htime)) le_rfl
        exact (hm₁.sub hm₂).comap_le _ (hf i hmem.2)
      calc
        P (⋂ i ∈ S, f i) = P (f j ∩ ⋂ i ∈ S.erase j, f i) := by
          rw [← Finset.set_biInter_insert, hsplit]
        _ = P (f j) * P (⋂ i ∈ S.erase j, f i) :=
          (Indep_iff _ _ _).1 (hind _ _ (htimes (Fin.castSucc_le_succ j))) _ _ (hf j hj) hleft
        _ = ∏ i ∈ S, P (f i) := by
          rw [ih _ (Finset.erase_ssubset hj) (fun i hi => hf i (Finset.mem_of_mem_erase hi)),
            ← Finset.prod_insert (f := fun i => P (f i)) (Finset.notMem_erase j S), hsplit]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

end MatrixChaos
