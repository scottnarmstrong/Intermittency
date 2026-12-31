module

public import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Root.Algebra.Copies
import Mathlib.Probability.Independence.InfinitePi

/-!
# Root expansions of the fields with copies

AZ `sections/07-root.tex:185`. The copies live on an independent probability space `(W, ρ)`; the
fields with copies are the fields of a family of shells `f (ω, w)` which agrees with `ω` up to the
cutoff `c_V` and has the law of the shells. Then the `𝓕_{≤c_V}`-measurable variables, in
particular the pure factors, do not change, and a root expansion of `Y` gives one of `Y ∘ f` with
the same norms and coefficients measurable with respect to `𝒰_V` and the copies. The operations
of l.root.calculus(a),(b) and l.root.threshold are stated for arbitrary expansions and apply as
they stand; l.root.calculus(c) is `exists_conditionalCopies`, in
`AnomalousScaling.Root.Threshold.CopiesConditional`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Root

variable {d : ℕ}

/-- Replacing any set of shells by those of an independent sample preserves the law of the
shells. -/
theorem measurePreserving_replaceShells (M : ABKModel d) (S : Set ℤ) [DecidablePred (· ∈ S)] :
    MeasurePreserving (fun (x : (ℤ → ShellField d) × (ℤ → ShellField d)) (k : ℤ) ↦
        if k ∈ S then x.2 k else x.1 k)
      (M.P.toMeasure.prod M.P.toMeasure) M.P.toMeasure := by
  have hm : ∀ k : ℤ, Measurable fun ω : ℤ → ShellField d ↦ ω k := fun k ↦ measurable_pi_apply k
  let copy (k : ℤ) (x : (ℤ → ShellField d) × (ℤ → ShellField d)) : ShellField d :=
    if k ∈ S then x.2 k else x.1 k
  have hcopy : ∀ k, Measurable (copy k) := fun k ↦
    show Measurable fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
        if k ∈ S then x.2 k else x.1 k by
      split_ifs
      exacts [(hm k).comp measurable_snd, (hm k).comp measurable_fst]
  have hlaw : ∀ k, (M.P.toMeasure.prod M.P.toMeasure).map (copy k) =
      M.P.toMeasure.map fun ω ↦ ω k := fun k ↦ by
    by_cases hk : k ∈ S
    · rw [show copy k = (fun ω ↦ ω k) ∘ Prod.snd by funext x; exact ite_eq_left hk,
        ← Measure.map_map (hm k) measurable_snd, measurePreserving_snd.map_eq]
    · rw [show copy k = (fun ω ↦ ω k) ∘ Prod.fst by funext x; exact ite_eq_right hk,
        ← Measure.map_map (hm k) measurable_fst, measurePreserving_fst.map_eq]
  have hindep : iIndepFun copy (M.P.toMeasure.prod M.P.toMeasure) := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map hcopy).2 ?_
    simp_rw [hlaw]
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    have hpre : (fun x k ↦ copy k x) ⁻¹' Set.pi s t =
        Set.pi (s.filter (· ∉ S)) t ×ˢ Set.pi (s.filter (· ∈ S)) t := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter,
        and_imp, copy]
      refine ⟨fun h ↦ ⟨fun k hk hS ↦ by simpa only [ite_eq_right hS] using h k hk,
        fun k hk hS ↦ by simpa only [ite_eq_left hS] using h k hk⟩, fun h k hk ↦ ?_⟩
      split_ifs with hS
      exacts [h.2 k hk hS, h.1 k hk hS]
    have hP : ∀ u : Finset ℤ, M.P.toMeasure (Set.pi u t) =
        ∏ k ∈ u, M.P.toMeasure.map (fun ω ↦ ω k) (t k) := fun u ↦ by
      have h := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).1 M.shellPrefix.independent
      rw [show (fun (ω : ℤ → ShellField d) k ↦ ω k) = id from rfl, Measure.map_id] at h
      have : ∀ k : ℤ, IsProbabilityMeasure (M.P.toMeasure.map fun ω ↦ ω k) := fun k ↦
        (Measure.isProbabilityMeasure_map_iff (hm k).aemeasurable).2 inferInstance
      conv_lhs => rw [h]
      exact Measure.infinitePi_pi _ fun k _ ↦ ht k
    rw [Measure.map_apply (measurable_pi_iff.2 hcopy)
        (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k),
      hpre, Measure.prod_prod, hP, hP, mul_comm, Finset.prod_filter_mul_prod_filter_not]
  have h := measurePreserving_shellCopy hm hcopy M.shellPrefix.independent hindep hlaw
  rwa [show (fun (ω : ℤ → ShellField d) k ↦ ω k) = id from rfl, Measure.map_id] at h

/-! ### The space of the shells and the copies -/

variable {W : Type*} [MeasurableSpace W]

/-- The σ-algebra of the completion of the joint law of the shells and the copies. -/
@[expose, instance_reducible]
noncomputable def copySigma (M : ABKModel d) (ρ : Measure W) :
    MeasurableSpace ((ℤ → ShellField d) × W) :=
  @NullMeasurableSpace.instMeasurableSpace _ Prod.instMeasurableSpace (M.P.toMeasure.prod ρ)

/-- The completion of the joint law of the shells and the copies. -/
@[expose] noncomputable def copyLaw (M : ABKModel d) (ρ : Measure W) :
    @Measure ((ℤ → ShellField d) × W) (copySigma M ρ) :=
  (M.P.toMeasure.prod ρ).completion

instance (M : ABKModel d) (ρ : Measure W) [IsProbabilityMeasure ρ] :
    @IsProbabilityMeasure _ (copySigma M ρ) (copyLaw M ρ) :=
  @IsProbabilityMeasure.mk _ (copySigma M ρ) (copyLaw M ρ)
    (measure_univ (μ := M.P.toMeasure.prod ρ))

/-- The σ-algebra of `𝒰_V` and the copies. -/
@[expose, instance_reducible]
noncomputable def copyOutside (M : ABKModel d) (ρ : Measure W) (V : Window d) :
    MeasurableSpace ((ℤ → ShellField d) × W) :=
  completion (M.P.toMeasure.prod ρ) (MeasurableSpace.comap Prod.fst (outsideSigma M V) ⊔
    MeasurableSpace.comap Prod.snd inferInstance)

/-- A law-preserving map of the shells and copies preserves the completed laws. -/
theorem measurePreserving_copyLaw (M : ABKModel d) (ρ : Measure W)
    {f : (ℤ → ShellField d) × W → ℤ → ShellField d}
    (hf : MeasurePreserving f (M.P.toMeasure.prod ρ) M.P.toMeasure) :
    @MeasurePreserving _ _ (copySigma M ρ) (completedSigma M) f (copyLaw M ρ)
      (completedLaw M) := by
  have hm : @Measurable _ _ (copySigma M ρ) (completedSigma M) f := fun _ hs ↦
    NullMeasurableSet.preimage hs hf.quasiMeasurePreserving
  refine @MeasurePreserving.mk _ _ (copySigma M ρ) (completedSigma M) f _ _ hm ?_
  refine @Measure.ext _ (completedSigma M) _ _ fun s hs ↦ ?_
  rw [@Measure.map_apply _ _ (copySigma M ρ) (completedSigma M) _ _ hm s hs]
  exact hf.measure_preimage hs

theorem copyOutside_le_copySigma (M : ABKModel d) (ρ : Measure W) [IsProbabilityMeasure ρ]
    (V : Window d) : copyOutside M ρ V ≤ copySigma M ρ := by
  refine sup_le (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le fun _ hs ↦
    NullMeasurableSet.of_null hs)
  · refine (MeasurableSpace.comap_mono (outsideSigma_le_completedSigma M V)).trans ?_
    rintro _ ⟨t, ht, rfl⟩
    exact NullMeasurableSet.preimage ht measurePreserving_fst.quasiMeasurePreserving
  · exact measurable_snd.comap_le.trans fun _ hs ↦ MeasurableSet.nullMeasurableSet hs

/-- The variables measurable up to the cutoff `c_V` do not change when shells above `c_V` are
replaced by copies. In particular neither do the canonical errors and the count. -/
theorem comp_shellCopies_ae_eq (M : ABKModel d) (cV : ℤ) (ρ : Measure W)
    {f : (ℤ → ShellField d) × W → ℤ → ShellField d}
    (hf : MeasurePreserving f (M.P.toMeasure.prod ρ) M.P.toMeasure)
    (hlow : ∀ x, ∀ k ≤ cV, f x k = x.1 k) [IsProbabilityMeasure ρ]
    {g : (ℤ → ShellField d) → ℝ≥0∞} (hg : Measurable[sigmaLE M cV Set.univ] g) :
    (fun x ↦ g (f x)) =ᵐ[M.P.toMeasure.prod ρ] fun x ↦ g x.1 := by
  let T (ω : ℤ → ShellField d) (k : Set.Iic cV) : ShellField d := ω k
  have hT : Measurable T := measurable_pi_iff.2 fun k ↦ measurable_pi_apply _
  have hle : (⨆ k ≤ cV, ⨆ x ∈ (Set.univ : Set (Vec d)),
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ≤
      MeasurableSpace.comap T inferInstance := by
    refine iSup₂_le fun k hk ↦ iSup₂_le fun x _ ↦ ?_
    have h : Measurable fun s : Set.Iic cV → ShellField d ↦ s ⟨k, hk⟩ x :=
      (ShellField.measurable_eval x).comp (measurable_pi_apply _)
    exact (MeasurableSpace.comap_comp.symm.trans_le (MeasurableSpace.comap_mono h.comap_le) :
      MeasurableSpace.comap ((fun s : Set.Iic cV → ShellField d ↦ s ⟨k, hk⟩ x) ∘ T) _ ≤ _)
  have hae : sigmaLE M cV Set.univ ≤
      eventuallyMeasurableSpace (MeasurableSpace.comap T inferInstance) (ae M.P.toMeasure) :=
    sup_le (hle.trans le_eventuallyMeasurableSpace) (MeasurableSpace.generateFrom_le fun s hs ↦
      ⟨∅, MeasurableSpace.measurableSet_empty _, ae_eq_empty.2 hs⟩)
  refine Filter.EventuallyEq.of_forall_separating_preimage MeasurableSet fun U hU ↦ ?_
  obtain ⟨t, ⟨u, -, rfl⟩, ht⟩ := hae _ (hg hU)
  have hfT : f ⁻¹' (T ⁻¹' u) = Prod.fst ⁻¹' (T ⁻¹' u) := by
    ext x
    exact iff_of_eq (congrArg (· ∈ u) (funext fun k : Set.Iic cV ↦ hlow x k k.2))
  exact (hf.quasiMeasurePreserving.preimage_ae_eq ht).trans <| (Filter.EventuallyEq.of_eq hfT).trans
    (measurePreserving_fst.quasiMeasurePreserving.preimage_ae_eq ht).symm

/-- A root expansion of a variable of the shells and the copies: the pure factors are those of
the original shells. -/
abbrev CopyExpansion [NeZero d] (M : ABKModel d) (ρ : Measure W) (ν γ : ℝ) (σbar : ℤ → ℝ)
    (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (V : Window d) (cV : ℤ) (s₀ rs : ℝ) (ι : Type*)
    [Countable ι] (Y : (ℤ → ShellField d) × W → ℝ≥0∞) :=
  Algebra.Expansion (m := copySigma M ρ) ι (copyLaw M ρ) (copyOutside M ρ V)
    (fun x ↦ rootCountExp ν σbar CX δcnt ε₀ h T V cV x.1)
    (fun j x ↦ rootError ν γ σbar V cV s₀ rs j x.1) Y

/-- **Copies** (`07:185`). A root expansion of `Y` gives one of `Y ∘ f`, the same variable for
the fields with copies, with the same indices and norms. With `f = Prod.fst` it also places the
expansions of the original fields on the same space. -/
theorem exists_copyExpansion [NeZero d] (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) (γ : ℝ)
    {σbar : ℤ → ℝ} (hσ : ∀ l, 0 < σbar l) (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (V : Window d)
    {cV : ℤ} (hcV : V.scale ≤ cV) (s₀ rs : ℝ) (ρ : Measure W) [IsProbabilityMeasure ρ]
    {f : (ℤ → ShellField d) × W → ℤ → ShellField d}
    (hf : MeasurePreserving f (M.P.toMeasure.prod ρ) M.P.toMeasure)
    (hlow : ∀ x, ∀ k ≤ cV, f x k = x.1 k)
    (hup : ∀ k, cV < k → Measurable[MeasurableSpace.comap
        (fun x : (ℤ → ShellField d) × W ↦ x.1 k) inferInstance ⊔
        MeasurableSpace.comap Prod.snd inferInstance] fun x ↦ f x k)
    {ι : Type*} [Countable ι] {Y : (ℤ → ShellField d) → ℝ≥0∞}
    (E : RootExpansion M ν γ σbar CX δcnt ε₀ h T V cV s₀ rs ι Y) :
    ∃ E' : CopyExpansion M ρ ν γ σbar CX δcnt ε₀ h T V cV s₀ rs ι (fun x ↦ Y (f x)),
      E'.index = E.index ∧ (∀ i, E'.coeff i = fun x ↦ E.coeff i (f x)) ∧
        ∀ (CX' : ℝ) (profile : ℕ → ℝ≥0∞) (q : ℝ≥0∞),
          E'.norm CX' profile q = E.norm CX' profile q := by
  have hf' := measurePreserving_copyLaw M ρ hf
  -- the null sets and the generators of `𝒰_V` pull back into `copyOutside`
  have hnull : MeasurableSpace.comap f
      (MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}) ≤ copyOutside M ρ V := by
    rw [MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨s, hs, rfl⟩
    exact le_sup_right (a := MeasurableSpace.comap Prod.fst (outsideSigma M V) ⊔
      MeasurableSpace.comap Prod.snd inferInstance) _
      (MeasurableSpace.measurableSet_generateFrom (hf.quasiMeasurePreserving.preimage_null hs))
  have hfst : ∀ m₀ : MeasurableSpace (ℤ → ShellField d), m₀ ≤ outsideSigma M V →
      MeasurableSpace.comap Prod.fst m₀ ≤ copyOutside M ρ V := fun _ hm ↦
    (MeasurableSpace.comap_mono hm).trans (le_sup_left.trans le_sup_left)
  have hshell : ∀ k, V.scale < k →
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance ≤ outsideSigma M V :=
    fun k hk ↦ le_trans (le_trans (le_iSup₂_of_le k hk le_rfl) le_sup_left)
      (show sigmaGT M V.scale ≤ outsideSigma M V from le_sup_left)
  have hout : MeasurableSpace.comap f (outsideSigma M V) ≤ copyOutside M ρ V := by
    rw [outsideSigma, sigmaGT, sigmaLE, completion, completion, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_sup, MeasurableSpace.comap_sup]
    refine sup_le (sup_le ?_ hnull) (sup_le ?_ hnull)
    · simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      refine iSup₂_le fun k hk ↦ ?_
      rcases le_or_gt k cV with hk' | hk'
      · rw [show (fun ω : ℤ → ShellField d ↦ ω k) ∘ f = (fun ω ↦ ω k) ∘ Prod.fst from
          funext fun x ↦ hlow x k hk', ← MeasurableSpace.comap_comp]
        exact hfst _ (hshell k hk)
      · refine le_trans (hup k hk').comap_le (sup_le ?_ (le_sup_right.trans le_sup_left))
        exact MeasurableSpace.comap_comp.symm.trans_le (hfst _ (hshell k hk))
    · simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      refine iSup₂_le fun k hk ↦ iSup₂_le fun z hz ↦ ?_
      rw [show (fun ω : ℤ → ShellField d ↦ ω k z) ∘ f = (fun ω ↦ ω k z) ∘ Prod.fst from
        funext fun x ↦ congrArg (fun j : ShellField d ↦ j z) (hlow x k (hk.trans hcV)),
        ← MeasurableSpace.comap_comp]
      refine hfst _ (le_trans ?_ (show sigmaLE M V.scale (closure (V.nbhd (rho2 d)))ᶜ ≤
        outsideSigma M V from le_sup_right))
      refine le_trans ?_ le_sup_left
      exact le_iSup_of_le k (le_iSup_of_le hk (le_iSup_of_le z (le_iSup_of_le hz le_rfl)))
  let E₀ := Algebra.Expansion.comap (m := completedSigma M) (m' := copySigma M ρ) (f := f) E hf'
    hout rfl (fun _ ↦ rfl)
  have hpure : ∀ᵐ x ∂copyLaw M ρ, ∀ i,
      (E.index i).eval (rootCountExp ν σbar CX δcnt ε₀ h T V cV)
          (rootError ν γ σbar V cV s₀ rs) (f x) =
        (E.index i).eval (rootCountExp ν σbar CX δcnt ε₀ h T V cV)
          (rootError ν γ σbar V cV s₀ rs) x.1 := by
    refine ae_all_iff.2 fun i ↦ comp_shellCopies_ae_eq M cV ρ hf hlow ?_
    refine (measurable_pureFactor M hν γ hσ CX δcnt ε₀ h T V hcV s₀ rs (E.index i)).mono ?_ le_rfl
    exact sup_le (le_trans (iSup₂_le fun k hk ↦ iSup₂_le fun z _ ↦
      le_iSup₂_of_le k hk (le_iSup₂_of_le z (Set.mem_univ z) le_rfl)) le_sup_left) le_sup_right
  refine ⟨⟨E₀.coeff, E₀.measurable_coeff, E.index, ?_⟩, rfl, fun _ ↦ rfl, fun CX' profile q ↦ ?_⟩
  · filter_upwards [E₀.dominates, hpure] with x hx hp
    exact hx.trans_eq (tsum_congr fun i ↦ congrArg (E.coeff i (f x) * ·) (hp i))
  · exact tsum_congr fun i ↦ congrArg ((E.index i).profile CX' profile * ·)
      (eLpNorm_comp_measurePreserving (p := q) (μ := copyLaw M ρ) (ν := completedLaw M)
        (g := E.coeff i) (f := f) ((E.measurable_coeff i).mono
          (outsideSigma_le_completedSigma M V) le_rfl).aestronglyMeasurable hf')

end AnomalousScaling.Root
