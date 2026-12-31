module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # The future increments of an adapted process with increments independent of the past

If `Z` is adapted to `𝓕` and `Z_t - Z_s` is independent of `𝓕_s`, then the whole future
`(Z_{t+s} - Z_t)_s` is independent of `𝓕_t` (the clause of `exists_gramEquation_leftBrownian`,
`sections/01-statements.tex:196`). Induction on the finite sets of times, peeling off the last one.
-/

public section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

/-- If `A ⟂ B`, `A, B ≤ 𝒞` and `D ⟂ 𝒞`, then `A ⊔ D ⟂ B`. -/
theorem gram_indep_sup_of_indep {Ω : Type*} {A B D 𝒞 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : A ≤ 𝒞) (hB : B ≤ 𝒞) (h𝒞 : 𝒞 ≤ mΩ) (hD' : D ≤ mΩ) (hAB : Indep A B P)
    (hD : Indep D 𝒞 P) : Indep (A ⊔ D) B P := by
  let p : Set (Set Ω) := {s | ∃ a d, MeasurableSet[A] a ∧ MeasurableSet[D] d ∧ s = a ∩ d}
  have hp : IsPiSystem p := by
    rintro _ ⟨a₁, d₁, ha₁, hd₁, rfl⟩ _ ⟨a₂, d₂, ha₂, hd₂, rfl⟩ -
    exact ⟨a₁ ∩ a₂, d₁ ∩ d₂, ha₁.inter ha₂, hd₁.inter hd₂, by ext; simp only [Set.mem_inter_iff]; tauto⟩
  have hgen : A ⊔ D = MeasurableSpace.generateFrom p := by
    refine le_antisymm (sup_le (fun a ha => MeasurableSpace.measurableSet_generateFrom
      ⟨a, Set.univ, ha, @MeasurableSet.univ _ D, (Set.inter_univ a).symm⟩)
      (fun d hd => MeasurableSpace.measurableSet_generateFrom
      ⟨Set.univ, d, @MeasurableSet.univ _ A, hd, (Set.univ_inter d).symm⟩)) ?_
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨a, d, ha, hd, rfl⟩
    exact (le_sup_left (a := A) (b := D) _ ha).inter (le_sup_right (a := A) (b := D) _ hd)
  refine IndepSets.indep (m1 := A ⊔ D) (m2 := B) (_mΩ := mΩ) (p1 := p)
    (p2 := {s | MeasurableSet[B] s}) (sup_le (hA.trans h𝒞) hD') (hB.trans h𝒞) hp
    (@MeasurableSpace.isPiSystem_measurableSet _ B) hgen
    (@MeasurableSpace.generateFrom_measurableSet _ B).symm ?_
  rw [IndepSets_iff]
  rintro _ b ⟨a, d, ha, hd, rfl⟩ hb
  have h1 : P (d ∩ a) = P d * P a := (Indep_iff _ _ _).1 hD d a hd (hA _ ha)
  have h2 : P (d ∩ (a ∩ b)) = P d * P (a ∩ b) := (Indep_iff _ _ _).1 hD d _ hd
    ((hA _ ha).inter (hB _ hb))
  rw [Set.inter_comm d a] at h1
  rw [show a ∩ d ∩ b = d ∩ (a ∩ b) by ext; simp only [Set.mem_inter_iff]; tauto, h2,
    (Indep_iff _ _ _).1 hAB a b ha hb, h1, mul_assoc]

/-- The future increments after `t` are independent of `𝓕_t`. -/
theorem gram_indep_future {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hZ : ∀ t, Measurable[𝓕 t] (Z t))
    (hind : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => Z t ω - Z s ω) inferInstance) (𝓕 s) P) (t : ℝ≥0) :
    Indep (⨆ s, MeasurableSpace.comap (fun ω => Z (t + s) ω - Z t ω) inferInstance) (𝓕 t) P := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  let Y (i : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ := Z (t + i) ω - Z t ω
  let m (I : Finset ℝ≥0) : MeasurableSpace Ω := ⨆ i ∈ I, MeasurableSpace.comap (Y i) inferInstance
  have hY (i : ℝ≥0) : Measurable[𝓕 (t + i)] (Y i) :=
    ((hZ (t + i)).sub ((hZ t).mono (𝓕.mono le_self_add) le_rfl))
  have hmle (I : Finset ℝ≥0) : m I ≤ 𝓕 (t + I.sup id) := iSup₂_le fun i hi =>
    ((hY i).mono (𝓕.mono (add_le_add le_rfl (Finset.le_sup (f := id) hi))) le_rfl).comap_le
  have key (I : Finset ℝ≥0) : Indep (m I) (𝓕 t) P := by
    induction I using Finset.induction_on_max with
    | empty => simp only [m, Finset.notMem_empty, iSup_false, iSup_bot]; exact indep_bot_left _
    | insert a s hlt ih =>
      have hsup : s.sup id ≤ a := Finset.sup_le fun x hx => (hlt x hx).le
      have hD : Indep (MeasurableSpace.comap (fun ω => Z (t + a) ω - Z (t + s.sup id) ω)
          inferInstance) (𝓕 (t + s.sup id)) P := hind _ _ (add_le_add le_rfl hsup)
      have hms : m (insert a s) = m s ⊔ MeasurableSpace.comap (Y a) inferInstance := by
        simp only [m, Finset.iSup_insert, sup_comm]
      have hDm : Measurable fun ω => Z (t + a) ω - Z (t + s.sup id) ω :=
        ((hZ (t + a)).mono (𝓕.le _) le_rfl).fun_sub ((hZ _).mono (𝓕.le _) le_rfl)
      have hT := gram_indep_sup_of_indep (hmle s) (𝓕.mono le_self_add) (𝓕.le _)
        hDm.comap_le ih hD
      refine indep_of_indep_of_le_left hT ?_
      rw [hms]
      refine sup_le le_sup_left (Measurable.comap_le ?_)
      have hYm : Measurable[m s ⊔ MeasurableSpace.comap
          (fun ω => Z (t + a) ω - Z (t + s.sup id) ω) inferInstance] (Y (s.sup id)) := by
        rcases s.eq_empty_or_nonempty with rfl | hne
        · have : Y (Finset.sup ∅ id) = fun _ => 0 := by
            funext ω; simp [Y]
          rw [this]; exact measurable_const
        · obtain ⟨i, hi, hie⟩ := Finset.exists_mem_eq_sup s hne id
          rw [hie]
          exact Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂ (f := fun i (_ : i ∈ s) =>
            MeasurableSpace.comap (Y i) inferInstance) i hi))
      have hYa : Y a = fun ω => (Z (t + a) ω - Z (t + s.sup id) ω) + Y (s.sup id) ω := by
        funext ω; simp only [Y]; abel
      rw [hYa]
      exact (Measurable.of_comap_le le_sup_right).add hYm
  have hmono : Monotone m := fun I J hIJ => iSup₂_le fun i hi => le_iSup₂_of_le i (hIJ hi) le_rfl
  refine indep_of_indep_of_le_left (indep_iSup_of_directed_le key
    (fun I => (iSup₂_le fun i _ => ((hY i).mono (𝓕.le _) le_rfl).comap_le)) (𝓕.le t)
    hmono.directed_le) ?_
  exact iSup_le fun i => le_iSup_of_le {i} (le_iSup₂_of_le i (Finset.mem_singleton_self i) le_rfl)

end MatrixChaos
