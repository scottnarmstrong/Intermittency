module

public import AnomalousScaling.Root.Threshold.Copies
public import AnomalousScaling.Frozen.Defs.sigmaBar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Resampling a single shell on the two-copy space

The law of a configuration is unchanged when one shell is replaced by either
copy. The resulting root expansion uses the same pure factors as the original.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Single-shell replacement by a sample of the marginal shell law preserves
the law of the independent shell configuration. -/
theorem oneShell_update_measurePreserving {d : ℕ} (M : ABKModel d) (k : ℤ) :
    MeasurePreserving
      (fun z : (ℤ → ShellField d) × ShellField d ↦ Function.update z.1 k z.2)
      (M.P.toMeasure.prod (M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω k))
      M.P.toMeasure := by
  classical
  refine ⟨measurable_update', ?_⟩
  let η := M.P.toMeasure
  let f := fun ω : ℤ → ShellField d ↦ ω k
  have hf : Measurable f := measurable_pi_apply k
  have hm : η.prod (η.map f) = Measure.map (Prod.map id f) (η.prod η) := by
    rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]
  change Measure.map _ (η.prod (η.map f)) = η
  have hu : Measurable fun z : (ℤ → ShellField d) × ShellField d ↦ Function.update z.1 k z.2 :=
    measurable_update'
  rw [hm, Measure.map_map hu (measurable_id.prodMap hf)]
  have he : (fun z : (ℤ → ShellField d) × ShellField d ↦ Function.update z.1 k z.2) ∘
      Prod.map id f =
      (fun (z : (ℤ → ShellField d) × (ℤ → ShellField d)) (j : ℤ) ↦
        if j ∈ ({k} : Set ℤ) then z.2 j else z.1 j) := by
    funext z j
    by_cases hj : j = k
    · subst j
      simp only [Function.comp_apply, Prod.map_snd, Function.update_self, Set.mem_singleton_iff,
        ↓reduceIte, f]
    · simp only [Function.comp_apply, Prod.map_fst, id_eq, Function.update_of_ne hj,
        Set.mem_singleton_iff, hj, ↓reduceIte]
  rw [he]
  exact (measurePreserving_replaceShells M ({k} : Set ℤ)).map_eq

/-- The configuration in a two-copy experiment may be the original or the
configuration obtained using either copy. -/
theorem exists_oneShell_copy_expansion {d : ℕ} [NeZero d] (M : ABKModel d)
    {k : ℤ} (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (V : Window d)
    {cV : ℤ} (hcV : V.scale ≤ cV) (hk : cV < k) (s₀ rs : ℝ)
    {ι : Type*} [Countable ι] {Y : (ℤ → ShellField d) → ℝ≥0∞}
    (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y)
    (a : Fin 3) :
    let ν := Measure.map (fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure
    let f : (ℤ → ShellField d) × ShellField d × ShellField d → ℤ → ShellField d :=
      ![Prod.fst, fun z ↦ Function.update z.1 k z.2.1, fun z ↦ Function.update z.1 k z.2.2] a
    ∃ F : CopyExpansion M (ν.prod ν) M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι
      (fun z ↦ Y (f z)), F.index = E.index ∧
        (∀ i, F.coeff i = fun z ↦ E.coeff i (f z)) ∧
        ∀ C rad q, F.norm C rad q = E.norm C rad q := by
  intro ν f
  have hmk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmk.aemeasurable).2 inferInstance
  have hproj (b : Fin 2) : MeasurePreserving
      (![Prod.fst, Prod.snd] b : ShellField d × ShellField d → ShellField d) (ν.prod ν) ν := by
    fin_cases b
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  have hupd (b : Fin 2) : MeasurePreserving
      (fun z : (ℤ → ShellField d) × ShellField d × ShellField d ↦
        Function.update z.1 k (![Prod.fst, Prod.snd] b z.2)) (M.P.toMeasure.prod (ν.prod ν)) M.P.toMeasure := by
    exact (oneShell_update_measurePreserving M k).comp ((MeasurePreserving.id _).prod (hproj b))
  have hf : MeasurePreserving f (M.P.toMeasure.prod (ν.prod ν)) M.P.toMeasure := by
    fin_cases a
    · exact measurePreserving_fst
    · exact hupd 0
    · exact hupd 1
  have hlow z l (hl : l ≤ cV) : f z l = z.1 l := by
    have hne := (hl.trans_lt hk).ne
    fin_cases a
    · rfl
    · exact Function.update_of_ne hne _ _
    · exact Function.update_of_ne hne _ _
  have hup (l : ℤ) (_hl : cV < l) :
      Measurable[MeasurableSpace.comap
          (fun z : (ℤ → ShellField d) × ShellField d × ShellField d ↦ z.1 l) inferInstance ⊔
        MeasurableSpace.comap Prod.snd inferInstance] fun z ↦ f z l := by
    let W := (ℤ → ShellField d) × ShellField d × ShellField d
    let G := MeasurableSpace.comap (fun z : W ↦ z.1 l) inferInstance ⊔
      MeasurableSpace.comap (Prod.snd : W → ShellField d × ShellField d) inferInstance
    have horg : Measurable[G] (fun z : W ↦ z.1 l) :=
      (comap_measurable _).mono le_sup_left le_rfl
    have hcopy (g : ShellField d × ShellField d → ShellField d) (hg : Measurable g) :
        Measurable[G] (fun z : W ↦ g z.2) :=
      (hg.comp (comap_measurable Prod.snd)).mono le_sup_right le_rfl
    fin_cases a
    · exact horg
    · change Measurable[G] (fun z : W ↦
        Function.update z.1 k z.2.1 l)
      by_cases hlk : l = k
      · subst l
        simp only [Function.update_self]
        exact hcopy _ measurable_fst
      · simp only [Function.update_of_ne hlk]
        exact horg
    · change Measurable[G] (fun z : W ↦
        Function.update z.1 k z.2.2 l)
      by_cases hlk : l = k
      · subst l
        simp only [Function.update_self]
        exact hcopy _ measurable_snd
      · simp only [Function.update_of_ne hlk]
        exact horg
  obtain ⟨F, hF, hcoeff, hnorm⟩ := exists_copyExpansion M M.nu_pos M.gamma
    (fun l ↦ (Annealed.sigmaBar M l).2) CX δcnt ε₀ h T V hcV s₀ rs (ν.prod ν) hf hlow hup E
  exact ⟨F, hF, hcoeff, hnorm⟩

end AnomalousScaling.FirstOrder
