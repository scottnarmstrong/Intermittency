module

public import AnomalousScaling.Model.Core.Range
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.ZeroOne

/-!
# Finite range of dependence of the shells of scale at most `l`

AZ Lemma `l.pre.pullback`(a) (`sections/05-preliminaries.tex:38,51`): if `|x - x'| ≥ √d 3^l`
for all `x ∈ U` and `x' ∈ U'`, then `𝓕_{≤l}(U)` and `𝓕_{≤l}(U')` are independent.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- Every event of the completion of `m` agrees almost everywhere with an event of `m`. -/
private theorem exists_ae_eq_of_completion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : @Measure Ω mΩ) (m : MeasurableSpace Ω) (s : Set Ω)
    (hs : MeasurableSet[@completion Ω mΩ μ m] s) :
    ∃ t, MeasurableSet[m] t ∧ s =ᵐ[μ] t := by
  let m' : MeasurableSpace Ω :=
    { MeasurableSet' := fun s ↦ ∃ t, MeasurableSet[m] t ∧ s =ᵐ[μ] t
      measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m, Filter.EventuallyEq.rfl⟩
      measurableSet_compl := fun _ ⟨t, ht, hst⟩ ↦ ⟨tᶜ, ht.compl, hst.compl⟩
      measurableSet_iUnion := fun _ hf ↦ by
        choose t ht hft using hf
        exact ⟨⋃ i, t i, @MeasurableSet.iUnion _ _ m _ _ ht,
          Filter.EventuallyEqSet.countable_iUnion hft⟩ }
  have hle : @completion Ω mΩ μ m ≤ m' :=
    sup_le (fun s hs ↦ ⟨s, hs, Filter.EventuallyEq.rfl⟩)
      (MeasurableSpace.generateFrom_le fun s hs ↦
        ⟨∅, @MeasurableSet.empty _ m, ae_eq_empty.2 hs⟩)
  exact hle s hs

/-- Completing two independent `σ`-algebras keeps them independent. -/
theorem indep_completion {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} (h : Indep m₁ m₂ μ) :
    Indep (completion μ m₁) (completion μ m₂) μ := by
  rw [Indep_iff]
  intro s t hs ht
  obtain ⟨s', hs', hss⟩ := exists_ae_eq_of_completion μ m₁ s hs
  obtain ⟨t', ht', htt⟩ := exists_ae_eq_of_completion μ m₂ t ht
  rw [measure_congr (hss.inter htt), measure_congr hss, measure_congr htt]
  exact (Indep_iff _ _ _).1 h s' t' hs' ht'

/-- If the variables `X k` are independent and, for every `k`, two sub-`σ`-algebras `m k` and
`n k` of `σ(X k)` are independent, then `⨆ k, m k` and `⨆ k, n k` are independent. -/
private theorem pullback_indep_biSup {Ω ι : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω}
    {β : ι → Type*} [mβ : ∀ i, MeasurableSpace (β i)] {X : ∀ i, Ω → β i} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (m n : ∀ i, MeasurableSpace (β i))
    (hm : ∀ i, m i ≤ mβ i) (hn : ∀ i, n i ≤ mβ i)
    (S : Set ι) (hmn : ∀ i ∈ S, Indep ((m i).comap (X i)) ((n i).comap (X i)) μ) :
    Indep (⨆ i ∈ S, (m i).comap (X i)) (⨆ i ∈ S, (n i).comap (X i)) μ := by
  have := hX.isProbabilityMeasure
  have hle : ∀ (m : ∀ i, MeasurableSpace (β i)), (∀ i, m i ≤ mβ i) →
      (⨆ i ∈ S, (m i).comap (X i)) ≤ ‹MeasurableSpace Ω› := fun m hm ↦
    iSup₂_le fun i _ ↦ (MeasurableSpace.comap_mono (hm i)).trans (hXm i).comap_le
  refine IndepSets.indep (hle m hm) (hle n hn)
    (isPiSystem_piiUnionInter _ (fun i ↦ @MeasurableSpace.isPiSystem_measurableSet _
      ((m i).comap (X i))) S)
    (isPiSystem_piiUnionInter _ (fun i ↦ @MeasurableSpace.isPiSystem_measurableSet _
      ((n i).comap (X i))) S)
    (generateFrom_piiUnionInter_measurableSet _ S).symm
    (generateFrom_piiUnionInter_measurableSet _ S).symm ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨s, hs, f, hf, rfl⟩ ⟨t, ht, g, hg, rfl⟩
  classical
  choose! A hA hAf using fun i (hi : i ∈ s) ↦ hf i hi
  choose! B hB hBg using fun i (hi : i ∈ t) ↦ hg i hi
  set A' : ∀ i, Set (β i) := fun i ↦ if i ∈ s then A i else Set.univ with hA'
  set B' : ∀ i, Set (β i) := fun i ↦ if i ∈ t then B i else Set.univ with hB'
  have hA'm : ∀ i, MeasurableSet[m i] (A' i) := fun i ↦ by
    by_cases hi : i ∈ s
    · simp only [hA', ite_eq_left hi]; exact hA i hi
    · simp only [hA', ite_eq_right hi]; exact @MeasurableSet.univ _ (m i)
  have hB'm : ∀ i, MeasurableSet[n i] (B' i) := fun i ↦ by
    by_cases hi : i ∈ t
    · simp only [hB', ite_eq_left hi]; exact hB i hi
    · simp only [hB', ite_eq_right hi]; exact @MeasurableSet.univ _ (n i)
  have hf' : (⋂ i ∈ s, f i) = ⋂ i ∈ s ∪ t, X i ⁻¹' A' i := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_union]
    refine ⟨fun h i _ ↦ ?_, fun h i hi ↦ ?_⟩
    · by_cases hi : i ∈ s
      · simp only [hA', ite_eq_left hi, hAf i hi]; exact h i hi
      · simp only [hA', ite_eq_right hi]; trivial
    · have := h i (Or.inl hi)
      simp only [hA', ite_eq_left hi] at this
      rwa [← hAf i hi]
  have hg' : (⋂ i ∈ t, g i) = ⋂ i ∈ s ∪ t, X i ⁻¹' B' i := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_union]
    refine ⟨fun h i _ ↦ ?_, fun h i hi ↦ ?_⟩
    · by_cases hi : i ∈ t
      · simp only [hB', ite_eq_left hi, hBg i hi]; exact h i hi
      · simp only [hB', ite_eq_right hi]; trivial
    · have := h i (Or.inr hi)
      simp only [hB', ite_eq_left hi] at this
      rwa [← hBg i hi]
  have hprod : ∀ C : ∀ i, Set (β i), (∀ i, MeasurableSet[mβ i] (C i)) →
      μ (⋂ i ∈ s ∪ t, X i ⁻¹' C i) = ∏ i ∈ s ∪ t, μ (X i ⁻¹' C i) := fun C hC ↦
    hX.measure_inter_preimage_eq_mul (s ∪ t) fun i _ ↦ hC i
  rw [hf', hg', hprod A' fun i ↦ hm i _ (hA'm i), hprod B' fun i ↦ hn i _ (hB'm i),
    ← Finset.prod_mul_distrib]
  simp only [← Set.iInter_inter_distrib, ← Set.preimage_inter]
  rw [hprod _ fun i ↦ (hm i _ (hA'm i)).inter (hn i _ (hB'm i))]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hiS : i ∈ S := (Finset.mem_union.1 hi).elim (fun h ↦ hs h) fun h ↦ ht h
  rw [Set.preimage_inter]
  exact (Indep_iff _ _ _).1 (hmn i hiS) _ _ ⟨_, hA'm i, rfl⟩ ⟨_, hB'm i, rfl⟩

/-- `σ(j(x) : x ∈ U)` on one shell. -/
private abbrev shellPointSigma (U : Set (Vec d)) : MeasurableSpace (ShellField d) :=
  ⨆ x ∈ U, MeasurableSpace.comap (fun j : ShellField d ↦ j x) inferInstance

private theorem shellPointSigma_le (U : Set (Vec d)) :
    shellPointSigma U ≤ (inferInstance : MeasurableSpace (ShellField d)) :=
  iSup₂_le fun x _ ↦ (ShellField.continuous_eval x).measurable.comap_le

private theorem measurable_shellPointSigma {U : Set (Vec d)} {x : Vec d} (hx : x ∈ U) :
    Measurable[shellPointSigma U] fun j : ShellField d ↦ j x :=
  Measurable.of_comap_le (le_iSup₂ (f := fun x _ ↦
    MeasurableSpace.comap (fun j : ShellField d ↦ j x) inferInstance) x hx)

/-- The point `σ`-algebras of the shell `k` on two sets at distance `√d 3^k` are independent. -/
private theorem indep_shell (M : ABKModel d) (hrange : PointRangeDependence M) (k : ℤ)
    {U U' : Set (Vec d)} (hU : MeasurableSet U) (hU' : MeasurableSet U')
    (hdist : ∀ x ∈ U, ∀ x' ∈ U', Real.sqrt d * (3 : ℝ) ^ k ≤ Book.Ch02.vecNorm (x - x')) :
    Indep ((shellPointSigma U).comap fun ω : ℤ → ShellField d ↦ ω k)
      ((shellPointSigma U').comap fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure := by
  set c : ℝ := (3 : ℝ) ^ k with hc
  have hc0 : 0 < c := zpow_pos (by norm_num) k
  have h0 : Indep ((shellPointSigma (c⁻¹ • U)).comap fun ω : ℤ → ShellField d ↦ ω 0)
      ((shellPointSigma (c⁻¹ • U')).comap fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure := by
    have h := hrange (c⁻¹ • U) (c⁻¹ • U') (hU.const_smul₀ _) (hU'.const_smul₀ _) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
      have hnorm : Book.Ch02.vecNorm (c⁻¹ • x - c⁻¹ • x') =
          c⁻¹ * Book.Ch02.vecNorm (x - x') := by
        rw [← smul_sub, Book.Ch02.vecNorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hc0)]
        rfl
      rw [hnorm, inv_mul_eq_div, le_div_iff₀ hc0]
      exact hdist x hx x' hx')
    simpa only [shellPointSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def] using h
  have hmap : M.P.toMeasure.map (fun ω ↦ ω k) =
      (M.P.toMeasure.map fun ω ↦ ω 0).map (ShellField.triadicScale M.gamma k) := by
    have h := congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)
    simpa only [ShellField.shellMarginalLaw, ShellField.zeroShellLaw,
      ProbabilityMeasure.toMeasure_map] using h
  have hscale : ∀ (V : Set (Vec d)),
      Measurable[shellPointSigma (c⁻¹ • V), shellPointSigma V]
        (ShellField.triadicScale (d := d) M.gamma k) := by
    intro V
    refine Measurable.of_comap_le ?_
    simp only [shellPointSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun x hx ↦ ?_
    refine Measurable.comap_le ?_
    have hx' : c⁻¹ • x ∈ c⁻¹ • V := Set.smul_mem_smul_set hx
    have h : (fun j ↦ ShellField.triadicScale M.gamma k j x) =
        fun j : ShellField d ↦ (3 : ℝ) ^ (M.gamma * k) • j (c⁻¹ • x) := by
      funext j
      exact ShellField.triadicScale_apply _ _ _ _
    change Measurable[shellPointSigma (c⁻¹ • V)] fun j ↦ ShellField.triadicScale M.gamma k j x
    rw [h]
    refine @Measurable.of_eval _ _ _ (shellPointSigma (c⁻¹ • V)) _ _ fun i ↦
      @Measurable.of_eval _ _ _ (shellPointSigma (c⁻¹ • V)) _ _ fun j ↦ ?_
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_shellPointSigma hx'))).const_mul _
  have hmeas : ∀ S : Set (ShellField d), MeasurableSet S →
      M.P.toMeasure ((fun ω ↦ ω k) ⁻¹' S) =
        M.P.toMeasure ((fun ω ↦ ω 0) ⁻¹' (ShellField.triadicScale M.gamma k ⁻¹' S)) := by
    intro S hS
    have hs := (ShellField.measurable_triadicScale (d := d) M.gamma k)
    rw [← Measure.map_apply (measurable_pi_apply k) hS, hmap, Measure.map_apply hs hS,
      Measure.map_apply (measurable_pi_apply 0) (hs hS)]
  rw [Indep_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  have hAm := shellPointSigma_le U A hA
  have hBm := shellPointSigma_le U' B hB
  rw [← Set.preimage_inter, hmeas _ (hAm.inter hBm), hmeas _ hAm, hmeas _ hBm,
    Set.preimage_inter, Set.preimage_inter]
  exact (Indep_iff _ _ _).1 h0 _ _ ⟨_, hscale U hA, rfl⟩ ⟨_, hscale U' hB, rfl⟩

/-- **Finite range** (`l.pre.pullback`(a)): the shells of scale at most `l` are independent at
distance `√d 3^l`. -/
theorem indep_sigmaLE (M : ABKModel d) (hrange : PointRangeDependence M) (l : ℤ)
    {U U' : Set (Vec d)} (hU : MeasurableSet U) (hU' : MeasurableSet U')
    (hdist : ∀ x ∈ U, ∀ x' ∈ U', Real.sqrt d * (3 : ℝ) ^ l ≤ Book.Ch02.vecNorm (x - x')) :
    Indep (sigmaLE M l U) (sigmaLE M l U') M.P.toMeasure := by
  have hrw : ∀ V : Set (Vec d),
      (⨆ k ≤ l, ⨆ x ∈ V, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance)
        = ⨆ k ∈ Set.Iic l, (shellPointSigma V).comap fun ω : ℤ → ShellField d ↦ ω k := by
    intro V
    simp only [shellPointSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, Set.mem_Iic]
  unfold sigmaLE
  refine indep_completion ?_
  rw [hrw, hrw]
  refine pullback_indep_biSup (β := fun _ : ℤ ↦ ShellField d) M.shellPrefix.independent
    (fun k ↦ measurable_pi_apply k) _ _ (fun _ ↦ shellPointSigma_le U)
    (fun _ ↦ shellPointSigma_le U') (Set.Iic l) fun k hk ↦ ?_
  refine indep_shell M hrange k hU hU' fun x hx x' hx' ↦ le_trans ?_ (hdist x hx x' hx')
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hk) (Real.sqrt_nonneg _)

end AnomalousScaling
