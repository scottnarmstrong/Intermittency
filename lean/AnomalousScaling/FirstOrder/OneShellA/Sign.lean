module

public import AnomalousScaling.Block.Block.Resample
public import AnomalousScaling.Frozen.Defs.condSlope
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.subcube_subset_cube
public import AnomalousScaling.LocalStability.Defs.Slope
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.Fresh.Shell.Average
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Frozen.eq_coarseSlope_iff
import AnomalousScaling.LocalStability.Meas.Field
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# The second-difference identity of the coarse slope

AZ proof of Proposition `p.oneshell`(a), `sections/13-first-order.tex:440-446`. With
`k_a = L' + a`, the quantity `G_a(1)` is the coarse slope computed with the shells of scales
above `k_a` removed, `G_a(0)` the same with `j_{k_a}` removed too, and `G_a(-1)` the same with
`j_{k_a}` replaced by `-j_{k_a}`. Here `G_a(1) = osaG M hs i k_a`, `G_a(0) = osaG M hs i (k_a-1)`
and `G_a(-1) = osaG M hs i k_a ∘ osaNeg k_a`: the comparison slope of the cutoff fields
`a_k` on `□_m` and `a_{min L k}` on `W_z`, with the partial fresh matrix `osaT` of the shells in
`(L, k]` in the datum of the child. So `G_a(1) = G_{a+1}(0)`, `G_0 = osaG M hs i L'` and
`Σ_i = osaG M hs i m` almost surely. The identity `(e.fo.sign)` is `fo_sign`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability (compareSlope eq_compareSlope_iff)
open AnomalousScaling.Root (completedSigma completedLaw)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {n L' L m : ℤ}

/-- The sample with the shell `k` replaced by `-j_k`. -/
@[expose] noncomputable def osaNeg (k : ℤ) (ω : ℤ → ShellField d) : ℤ → ShellField d :=
  Function.update ω k (ShellField.negate (ω k))

theorem measurable_osaNeg (k : ℤ) : Measurable (osaNeg (d := d) k) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases h : i = k
  · subst h
    simp only [osaNeg, Function.update_self]
    exact ShellField.measurable_negate.comp (measurable_pi_apply i)
  · simp only [osaNeg, Function.update_of_ne h]
    exact measurable_pi_apply i

/-- Negating one shell preserves the law: the shells are independent, and each of them has a
symmetric law. -/
theorem measurePreserving_osaNeg (M : ABKModel d) (k : ℤ) :
    MeasurePreserving (osaNeg k) M.P.toMeasure M.P.toMeasure := by
  classical
  refine ⟨measurable_osaNeg k, ?_⟩
  set μ : ℤ → Measure (ShellField d) := fun i ↦ M.P.toMeasure.map fun ω ↦ ω i with hμ
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  have hP : M.P.toMeasure = Measure.infinitePi μ := by
    have h := (iIndepFun_iff_map_fun_eq_infinitePi_map
      (X := fun i (ω : ℤ → ShellField d) ↦ ω i) (P := M.P.toMeasure)
      fun i ↦ measurable_pi_apply i).1 M.shellPrefix.independent
    rwa [show (fun (ω : ℤ → ShellField d) i ↦ ω i) = id from rfl, Measure.map_id] at h
  set f : ℤ → ShellField d → ShellField d := fun i j ↦
    if i = k then ShellField.negate j else j with hf
  have hfm : ∀ i, Measurable (f i) := fun i ↦ by
    by_cases h : i = k
    · simp only [hf, ite_eq_left h]
      exact ShellField.measurable_negate
    · simp only [hf, ite_eq_right h]
      exact measurable_id
  have hneg : (fun ω : ℤ → ShellField d ↦ osaNeg k ω) = fun ω i ↦ f i (ω i) := by
    funext ω i
    by_cases h : i = k
    · subst h
      simp [osaNeg, hf]
    · simp [osaNeg, hf, h]
  have hμf : ∀ i, (μ i).map (f i) = μ i := fun i ↦ by
    by_cases h : i = k
    · have hf' : f i = ShellField.negate := by
        funext j
        simp [hf, h]
      have hinv : M.P.toMeasure.map (ShellField.negateSequence (d := d)) = M.P.toMeasure :=
        congrArg ProbabilityMeasure.toMeasure M.J3.negation
      rw [hf', hμ]
      simp only
      rw [Measure.map_map ShellField.measurable_negate (measurable_pi_apply i)]
      conv_rhs => rw [← hinv]
      rw [Measure.map_map (measurable_pi_apply i) ShellField.measurable_negateSequence]
      rfl
    · have hf' : f i = id := by
        funext j
        simp [hf, h]
      rw [hf', Measure.map_id]
  change M.P.toMeasure.map (fun ω ↦ osaNeg k ω) = M.P.toMeasure
  rw [hneg]
  conv_lhs => rw [hP]
  rw [Measure.infinitePi_map_pi (μ := μ) hfm]
  conv_rhs => rw [hP]
  exact congrArg _ (funext hμf)

/-- Negating one shell preserves the completed law. -/
theorem measurePreserving_osaNeg_completed (M : ABKModel d) (k : ℤ) :
    @MeasurePreserving _ _ (completedSigma M) (completedSigma M) (osaNeg k)
      (completedLaw M) (completedLaw M) := by
  have hmp := measurePreserving_osaNeg M k
  have hm : @Measurable _ _ (completedSigma M) (completedSigma M) (osaNeg k) :=
    fun s (hs : NullMeasurableSet s M.P.toMeasure) ↦ hs.preimage hmp.quasiMeasurePreserving
  have he : ∀ s : Set (ℤ → ShellField d), MeasurableSet[completedSigma M] s →
      completedLaw M (osaNeg k ⁻¹' s) = completedLaw M s := fun s hs ↦
    hmp.measure_preimage (show NullMeasurableSet s M.P.toMeasure from hs)
  exact @MeasurePreserving.mk _ _ (completedSigma M) (completedSigma M) (osaNeg k)
    (completedLaw M) (completedLaw M) hm (@Measure.ext _ (completedSigma M) _ _ fun s hs ↦
      (@Measure.map_apply _ _ (completedSigma M) (completedSigma M) (completedLaw M) _ hm s
        hs).trans (he s hs))

/-- A measure preserving map which fixes the events of `m` up to null sets does not change the
conditional expectations given `m`. -/
private theorem osa_condExp_comp {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (hinv : ∀ s, MeasurableSet[m] s → T ⁻¹' s =ᵐ[μ] s) {f : Ω → E} (hf : Integrable f μ) :
    μ[f ∘ T | m] =ᵐ[μ] μ[f | m] := by
  have hfT : Integrable (f ∘ T) μ := hT.integrable_comp_of_integrable hf
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfT
    (fun s _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  have hfm : AEStronglyMeasurable f (μ.map T) := by
    rw [hT.map_eq]
    exact hf.1
  rw [setIntegral_condExp hm hf hs]
  calc ∫ ω in s, f ω ∂μ = ∫ ω in s, f ω ∂(μ.map T) := by rw [hT.map_eq]
    _ = ∫ ω in T ⁻¹' s, f (T ω) ∂μ := setIntegral_map (hm s hs) hfm hT.measurable.aemeasurable
    _ = ∫ ω in s, f (T ω) ∂μ := setIntegral_congr_set (hinv s hs)

/-- The sets which `T` fixes up to null sets form a `σ`-algebra. -/
@[reducible] private def osaFixed {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → Ω) :
    MeasurableSpace Ω where
  MeasurableSet' s := T ⁻¹' s =ᵐ[μ] s
  measurableSet_empty := Filter.EventuallyEq.rfl
  measurableSet_compl _ hs := hs.compl
  measurableSet_iUnion g hg := by
    rw [Set.preimage_iUnion]
    exact Filter.EventuallyEqSet.countable_iUnion hg

/-- The negation of a shell of scale `k > L'` fixes the events of `𝓕_{≤L'}` up to null sets. -/
private theorem osa_preimage_osaNeg (M : ABKModel d) {L' k : ℤ} (hk : L' < k)
    {s : Set (ℤ → ShellField d)} (hs : MeasurableSet[sigmaLE M L' Set.univ] s) :
    osaNeg k ⁻¹' s =ᵐ[M.P.toMeasure] s := by
  have hqmp := (measurePreserving_osaNeg M k).quasiMeasurePreserving
  have h : sigmaLE M L' Set.univ ≤ osaFixed M.P.toMeasure (osaNeg k) := by
    refine sup_le (iSup₂_le fun j hj ↦ iSup₂_le fun x _ ↦ ?_)
      (MeasurableSpace.generateFrom_le fun s hs ↦ ?_)
    · rintro _ ⟨t, -, rfl⟩
      have hne : j ≠ k := (hj.trans_lt hk).ne
      have he : osaNeg k ⁻¹' ((fun ω : ℤ → ShellField d ↦ ω j x) ⁻¹' t) =
          (fun ω : ℤ → ShellField d ↦ ω j x) ⁻¹' t :=
        Set.ext fun ω ↦ iff_of_eq (congrArg (fun J : ShellField d ↦ J x ∈ t)
          (Function.update_of_ne hne _ ω))
      change osaNeg k ⁻¹' _ =ᵐ[M.P.toMeasure] _
      rw [he]
    · change osaNeg k ⁻¹' s =ᵐ[M.P.toMeasure] s
      have h0 : M.P.toMeasure s = 0 := hs
      exact (ae_eq_empty.2 (hqmp.preimage_null h0)).trans (ae_eq_empty.2 h0).symm
  exact h s hs

/-! ### The slopes `G_a` -/

/-- The grandchild lies in the child. -/
theorem osa_sub₁ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) :
    cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L :=
  (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1

/-- The child lies in the parent. -/
theorem osa_sub₂ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) :
    cube (latticePt n i.1.1) L ⊆ cube (latticePt n (0 : Fin d → ℤ)) m :=
  (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1

/-- The inner cube `I_z` of the child, as the set of the fresh matrix. -/
theorem osa_inner (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) :
    MeasurableSet (cube (latticePt n i.1.1) (L - 2)) ∧
      cube (latticePt n i.1.1) (L - 2) ⊆ cube (latticePt n (0 : Fin d → ℤ)) m ∧
      0 < volume (cube (latticePt n i.1.1) (L - 2)) :=
  subcube_subset_cube (x := 0) (by have := hs.2.1; omega) hs.2.2 (by simpa using i.2.1)

variable [NeZero d]

/-- The part of the fresh matrix `T_z` of the shells in `(L, k]`. -/
@[expose] noncomputable def osaT (M : ABKModel d)
    (i : pairIndex d n L' L m) (k : ℤ) (ω : ℤ → ShellField d) : Mat d :=
  ∑ j ∈ Finset.Ioc L k, AnomalousScaling.Block.blkShellTerm M (latticePt n 0) m (m - L).toNat
    (cube (latticePt n i.1.1) (L - 2)) j ω

/-- `G_a(1)` for `k = k_a`: the coarse slope computed with the shells of scales above `k`
removed. -/
@[expose] noncomputable def osaG (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (k : ℤ) (ω : ℤ → ShellField d) : Mat d :=
  compareSlope (cube_isDomain (latticePt n 0) m) (cube_isDomain (latticePt n i.1.1) L)
    (cube_isDomain (latticePt n i.1.2) L') (osa_sub₁ hs i) (osa_sub₂ hs i)
    (coeffField_isUniformlyElliptic M.nu_pos k ω (cube_isDomain _ m).2.1)
    (coeffField_isUniformlyElliptic M.nu_pos (min L k) ω (cube_isDomain _ L).2.1)
    (osaT M i k ω)

theorem osaT_of_le (M : ABKModel d)
    (i : pairIndex d n L' L m) {k : ℤ} (hk : k ≤ L) (ω : ℤ → ShellField d) :
    osaT M i k ω = 0 := by
  rw [osaT, Finset.Ioc_eq_empty (not_lt.2 hk), Finset.sum_empty]

/-- `Σ_i` is the last `G_a(1)`. -/
theorem osaG_top_ae (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) :
    ∀ᵐ ω ∂M.P.toMeasure, osaG M hs i m ω = coarseSlope M hs i ω := by
  filter_upwards [AnomalousScaling.Fresh.freshMatrix_eq_sum_oneShellMatrix M] with ω hω
  have hT : osaT M i m ω = blockFresh M hs i ω := by
    have h : m - ((m - L).toNat : ℤ) = L := by have := hs.2.2; omega
    rw [blockFresh, hω _ _ _ _ _, osaT, h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [AnomalousScaling.Block.blkShellTerm, h]
  have hmin : min L m = L := min_eq_left hs.2.2
  refine (eq_coarseSlope_iff M hs i ω _).2 fun ξ ↦ ?_
  have h := (eq_compareSlope_iff (cube_isDomain (latticePt n 0) m)
    (cube_isDomain (latticePt n i.1.1) L) (cube_isDomain (latticePt n i.1.2) L')
    (osa_sub₁ hs i) (osa_sub₂ hs i)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain _ m).2.1)
    (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
    (blockFresh M hs i ω) _).1 rfl ξ
  have he : osaG M hs i m ω = compareSlope (cube_isDomain (latticePt n 0) m)
      (cube_isDomain (latticePt n i.1.1) L) (cube_isDomain (latticePt n i.1.2) L')
      (osa_sub₁ hs i) (osa_sub₂ hs i)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain _ m).2.1)
      (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
      (blockFresh M hs i ω) := by
    rw [← hT]
    unfold osaG
    congr 1
    rw [hmin]
  rw [he, h]
  refine congrArg _ (Lp.ext ?_)
  exact (AnomalousScaling.LocalStability.coeFn_compareDifference _ _ _ _ _ _ _ _ ξ).trans
    (MemLp.coeFn_toLp _).symm

/-- `G_a` is measurable for any `σ`-algebra for which the two fields and the datum are. -/
theorem measurable_osaG_of {mΩ : MeasurableSpace (ℤ → ShellField d)} (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (k : ℤ)
    (hm : ∀ x a b, Measurable[mΩ] fun ω : ℤ → ShellField d ↦ coeffField M.nu k ω x a b)
    (hL : ∀ x a b, Measurable[mΩ] fun ω : ℤ → ShellField d ↦ coeffField M.nu (min L k) ω x a b)
    (hT : ∀ a b, Measurable[mΩ] fun ω ↦ osaT M i k ω a b) :
    Measurable[mΩ] (osaG M hs i k) := by
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
  exact AnomalousScaling.LocalStability.measurable_compareSlope_of_prod (cube_isDomain (latticePt n 0) m)
    (cube_isDomain (latticePt n i.1.1) L) (osa_sub₁ hs i) (osa_sub₂ hs i)
    (fun a b ↦ AnomalousScaling.LocalStability.measurable_coeffField_prod M.nu k a b fun x ↦ hm x a b)
    (fun a b ↦ AnomalousScaling.LocalStability.measurable_coeffField_prod M.nu (min L k) a b
      fun x ↦ hL x a b) _ _ hT a b

theorem measurable_osaT (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (k : ℤ) (a b : Fin d) :
    Measurable fun ω ↦ osaT M i k ω a b := by
  have h := osa_inner hs i
  simp only [osaT, Matrix.sum_apply]
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  simp only [AnomalousScaling.Block.blkShellTerm, Matrix.smul_apply, smul_eq_mul]
  exact ((AnomalousScaling.Fresh.measurable_average_oneShellMatrix (cube_isDomain _ m) h.1 h.2.1 h.2.2
    a b).comp (measurable_pi_apply j)).const_mul _

theorem measurable_osaG (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (k : ℤ) : Measurable (osaG M hs i k) :=
  measurable_osaG_of M hs i k
    (fun x a b ↦ (measurable_apply_entry x a b).comp (measurable_coeffField M.nu k))
    (fun x a b ↦ (measurable_apply_entry x a b).comp (measurable_coeffField M.nu (min L k)))
    (measurable_osaT M hs i k)

/-- `G_0` is `𝓕_{≤L'}`-measurable. -/
theorem measurable_osaG_bottom (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) : Measurable[sigmaLE M L' Set.univ] (osaG M hs i L') := by
  refine measurable_osaG_of M hs i L'
    (fun x a b ↦ measurable_coeffField_entry_sigmaLE M M.nu L' (Set.mem_univ x) a b)
    (fun x a b ↦ ?_) (fun a b ↦ ?_)
  · rw [min_eq_right hs.2.1]
    exact measurable_coeffField_entry_sigmaLE M M.nu L' (Set.mem_univ x) a b
  · simp only [osaT_of_le M i hs.2.1, Matrix.zero_apply]
    exact measurable_const

/-- **`(e.fo.sign)`** (`13:443-446`): `X_i = G_0 + (1/2) ∑_a E[δ²_a | 𝓕_{≤L'}]` with
`δ²_a = G_a(1) + G_a(-1) - 2 G_a(0)`. The hypothesis is the integrability of the `G_a(1)`. -/
theorem fo_sign (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m)
    (hint : ∀ k ∈ Finset.Icc L' m, Integrable (osaG M hs i k) (completedLaw M)) :
    condSlope M hs i =ᵐ[completedLaw M] fun ω ↦ osaG M hs i L' ω + (1 / 2 : ℝ) •
      ∑ k ∈ Finset.Ioc L' m, (completedLaw M)[fun ω' ↦ osaG M hs i k ω' +
        osaG M hs i k (osaNeg k ω') - (2 : ℝ) • osaG M hs i (k - 1) ω' |
          sigmaLE M L' Set.univ] ω := by
  have hLm : L' ≤ m := hs.2.1.trans hs.2.2
  have hle : sigmaLE M L' Set.univ ≤ completedSigma M :=
    AnomalousScaling.Root.sigmaLE_le_completedSigma M _ _
  have htop : condSlope M hs i =ᵐ[completedLaw M]
      (completedLaw M)[osaG M hs i m | sigmaLE M L' Set.univ] := by
    refine condExp_congr_ae ?_
    have h := osaG_top_ae M hs i
    exact ae_iff.2 (ae_iff.1 (h.mono fun _ hω ↦ hω.symm))
  have hbot : (completedLaw M)[osaG M hs i L' | sigmaLE M L' Set.univ] = osaG M hs i L' :=
    condExp_of_stronglyMeasurable hle
      (Measurable.stronglyMeasurable (β := Fin d → Fin d → ℝ) (measurable_osaG_bottom M hs i))
      (hint L' (Finset.mem_Icc.2 ⟨le_rfl, hLm⟩))
  have hstep : ∀ k ∈ Finset.Ioc L' m, ∀ᵐ ω ∂completedLaw M,
      (1 / 2 : ℝ) • (completedLaw M)[fun ω' ↦ osaG M hs i k ω' + osaG M hs i k (osaNeg k ω') -
          (2 : ℝ) • osaG M hs i (k - 1) ω' | sigmaLE M L' Set.univ] ω =
        (completedLaw M)[osaG M hs i k | sigmaLE M L' Set.univ] ω -
          (completedLaw M)[osaG M hs i (k - 1) | sigmaLE M L' Set.univ] ω := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.1 hk
    have h1 := hint k (Finset.mem_Icc.2 ⟨hk1.le, hk2⟩)
    have h0 := hint (k - 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hmpc := measurePreserving_osaNeg_completed M k
    have hN : Integrable (osaG M hs i k ∘ osaNeg k) (completedLaw M) := by
      let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
      exact hmpc.integrable_comp_of_integrable h1
    have hcond : (completedLaw M)[osaG M hs i k ∘ osaNeg k | sigmaLE M L' Set.univ]
        =ᵐ[completedLaw M] (completedLaw M)[osaG M hs i k | sigmaLE M L' Set.univ] :=
      osa_condExp_comp (mΩ := completedSigma M) hle hmpc
        (fun s hs' ↦ ae_iff.2 (ae_iff.1 (osa_preimage_osaNeg M hk1 hs'))) h1
    have e : (fun ω' ↦ osaG M hs i k ω' + osaG M hs i k (osaNeg k ω') -
        (2 : ℝ) • osaG M hs i (k - 1) ω') =
        (osaG M hs i k + osaG M hs i k ∘ osaNeg k) - (2 : ℝ) • osaG M hs i (k - 1) := rfl
    rw [e]
    filter_upwards [condExp_sub (h1.add hN) (h0.smul (2 : ℝ)) (sigmaLE M L' Set.univ),
      condExp_add h1 hN (sigmaLE M L' Set.univ),
      condExp_smul (2 : ℝ) (osaG M hs i (k - 1)) (sigmaLE M L' Set.univ) (μ := completedLaw M),
      hcond] with ω a b c e'
    rw [a, Pi.sub_apply, b, c, Pi.add_apply, Pi.smul_apply, e']
    module
  have htel : ∀ f : ℤ → Mat d, ∑ k ∈ Finset.Ioc L' m, (f k - f (k - 1)) = f m - f L' := by
    intro f
    refine Int.leInduction (m := L')
      (motive := fun u _ ↦ ∑ k ∈ Finset.Ioc L' u, (f k - f (k - 1)) = f u - f L') (by simp)
      (fun u hu ih ↦ ?_) m hLm
    have hI : Finset.Ioc L' (u + 1) = insert (u + 1) (Finset.Ioc L' u) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hI, Finset.sum_insert (by simp), ih, add_sub_cancel_right]
    abel
  have hall := (Finset.eventually_all (Finset.Ioc L' m)).2 hstep
  filter_upwards [htop, hall] with ω h1 h2
  rw [h1, Finset.smul_sum, Finset.sum_congr rfl h2,
    htel fun k ↦ (completedLaw M)[osaG M hs i k | sigmaLE M L' Set.univ] ω, hbot]
  abel

end AnomalousScaling.FirstOrder
