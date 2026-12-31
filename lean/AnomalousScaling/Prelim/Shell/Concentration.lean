module

public import AnomalousScaling.Prelim.Shell.Independence
public import AnomalousScaling.Common.SubGaussian.Cond.Hoeffding
public import Mathlib.Analysis.InnerProductSpace.PiL2
import AnomalousScaling.Model.Core.Facts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Concentration of sums of one-shell observables

AZ Lemma 5.9(b). Apply conditional Hoeffding to each coordinate in each
colour, then sum the bounds. The trivial σ-algebra gives the unconditional case.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise

namespace AnomalousScaling.Prelim.Shell

private theorem condCentred_clm {Ω E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → E} {a : Ω → ℝ} (hm : m ≤ mΩ) (hX : AEStronglyMeasurable X μ)
    (ha : AnomalousScaling.SubGaussian.CondPsi2Le X a m μ) (hc : AnomalousScaling.SubGaussian.CondCentred X m μ)
    (L : E →L[ℝ] F) :
    AnomalousScaling.SubGaussian.CondCentred (fun ω ↦ L (X ω)) m μ := by
  intro t ht hi
  let A (n : ℕ) := t ∩ {ω | a ω ≤ n}
  have hmA (n : ℕ) : MeasurableSet[m] (A n) := ht.inter (ha.1 measurableSet_Iic)
  have hmono : Monotone A := fun _ _ h ω hw ↦
    ⟨hw.1, (show a ω ≤ _ from hw.2).trans (Nat.cast_le.2 h)⟩
  have hU : ⋃ n, A n = t := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ Set.inter_subset_left) ?_
    intro ω hω
    obtain ⟨n, hn⟩ := exists_nat_ge (a ω)
    exact Set.mem_iUnion.2 ⟨n, hω, hn⟩
  have hz (n : ℕ) : ∫ ω in A n, L (X ω) ∂μ = 0 := by
    have hg := ha.condLExp_enorm_rpow_le hm hX le_rfl
    simp only [ENNReal.rpow_one, Real.sqrt_one, mul_one] at hg
    have hf : IntegrableOn X (A n) μ := by
      refine ⟨hX.restrict, ?_⟩
      rw [hasFiniteIntegral_iff_enorm, ← setLIntegral_condLExp hm μ _ (hmA n)]
      refine lt_of_le_of_lt (b := ∫⁻ _ in A n, ENNReal.ofReal (2 * n) ∂μ)
        (lintegral_mono_ae ?_) ?_
      · filter_upwards [ae_restrict_of_ae hg, ae_restrict_mem (hm _ (hmA n))] with ω hω hn
        exact hω.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hn.2 zero_le_two))
      · rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    rw [L.integral_comp_comm hf, hc _ (hmA n) hf, map_zero]
  have hlim := tendsto_setIntegral_of_monotone (fun n ↦ hm _ (hmA n)) hmono (hU.symm ▸ hi)
  simp only [hz, hU] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

open AnomalousScaling.SubGaussian in
private theorem condPsi2Le_sum_shellColour {d : ℕ} (M : ABKModel d)
    (hrange : PointRangeDependence M) (k : ℤ)
    {G : MeasurableSpace (ℤ → ShellField d)} (hG : G ≤ (MeasurableSpace.pi : MeasurableSpace (ℤ → ShellField d)))
    (hind : Indep (_mΩ := MeasurableSpace.pi) G (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
      (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P))
    {ι : Type*} (z : ι → Fin d → ℤ) (hz : Function.Injective z)
    (U : ι → Set (Vec d))
    (hU : ∀ i, U i = cube ((3 : ℝ) ^ k • fun a ↦ (z i a : ℝ)) (k + 1))
    (hmod : ∀ i j a, z i a % (d + 3 : ℤ) = z j a % (d + 3 : ℤ))
    (s : Finset ι) (Y : ι → (ℤ → ShellField d) → ℝ) (a : ι → (ℤ → ShellField d) → ℝ)
    (hY : ∀ i ∈ s, Measurable[G ⊔ MeasurableSpace.comap
      (fun (ω : ℤ → ShellField d) (x : U i) ↦ ω k x) inferInstance] (Y i))
    (h0 : ∀ i ∈ s, CondCentred (mΩ := MeasurableSpace.pi) (Y i) G (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P))
    (ha : ∀ i ∈ s, CondPsi2Le (mΩ := MeasurableSpace.pi) (Y i) (a i) G (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P)) :
    CondPsi2Le (mΩ := MeasurableSpace.pi) (fun ω ↦ ∑ i ∈ s, Y i ω) (fun ω ↦ √(48 * ∑ i ∈ s, a i ω ^ 2))
      G (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) := by
  let _ : MeasurableSpace (ℤ → ShellField d) := MeasurableSpace.pi
  let R (i : ι) (j : ShellField d) (x : U i) := j x
  have hR (i : ι) : Measurable (R i) :=
    Measurable.of_eval fun x ↦ (ShellField.continuous_eval x.val).measurable
  let W (i : ι) (ω : ℤ → ShellField d) := R i (ω k)
  have hW (i : ι) : Measurable (W i) := (hR i).comp (measurable_pi_apply k)
  have hi : iIndepFun W (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) :=
    iIndepFun_shellRestrictions M hrange k U
      (fun i ↦ hU i ▸ measurableSet_cube _ _) fun i j hij x hx y hy ↦
        shellCube_separated_of_emod_eq k (fun e ↦ hij (hz e)) (hmod i j)
          (hU i ▸ hx) (hU j ▸ hy)
  have hil : Indep G (⨆ i, MeasurableSpace.comap (W i) inferInstance) (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) := by
    refine indep_of_indep_of_le_right hind (iSup_le fun i ↦ ?_)
    rw [show W i = R i ∘ fun ω ↦ ω k from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hR i).comap_le
  exact (condPsi2Le_sum_of_iIndepFun hG hW hi hil s hY h0 ha).1

open AnomalousScaling.SubGaussian in
/-- Conditional vector concentration for the finite lattice sum in AZ Lemma 5.9(b). -/
theorem exists_condPsi2Le_latticeShellSum (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (G : MeasurableSpace (ℤ → ShellField d)), G ≤ (MeasurableSpace.pi : MeasurableSpace (ℤ → ShellField d)) →
      Indep (_mΩ := MeasurableSpace.pi) G (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
        (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) →
      ∀ (s : Finset (Fin d → ℤ)) (Y : (Fin d → ℤ) → (ℤ → ShellField d) → EuclideanSpace ℝ (Fin d))
        (a : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ),
      (∀ z ∈ s, Measurable[G ⊔ MeasurableSpace.comap (fun (ω : ℤ → ShellField d)
        (x : cube ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) (k + 1)) ↦ ω k x) inferInstance] (Y z)) →
      (∀ z ∈ s, CondCentred (mΩ := MeasurableSpace.pi) (Y z) G (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P)) →
      (∀ z ∈ s, CondPsi2Le (mΩ := MeasurableSpace.pi) (Y z) (a z) G (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P)) →
      CondPsi2Le (mΩ := MeasurableSpace.pi) (fun ω ↦ ∑ z ∈ s, Y z ω) (fun ω ↦ C * √(∑ z ∈ s, a z ω ^ 2))
        G (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) := by
  classical
  let N := d + 3
  let Colour := Fin d → Fin N
  let B : ℝ := Fintype.card Colour * √48
  let C : ℝ := 1 + d * B
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro M γ cstar hM k G hG hind s Y a hY h0 ha
  let _ : MeasurableSpace (ℤ → ShellField d) := MeasurableSpace.pi
  let U (z : Fin d → ℤ) := cube ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) (k + 1)
  let W (z : Fin d → ℤ) (ω : ℤ → ShellField d) (x : U z) := ω k x
  have hW (z : Fin d → ℤ) : Measurable (W z) :=
    Measurable.of_eval fun x ↦ (ShellField.continuous_eval x.val).measurable.comp
      (measurable_pi_apply k)
  have hm (z) (hz : z ∈ s) : Measurable (Y z) :=
    (hY z hz).mono (sup_le hG (hW z).comap_le) le_rfl
  let colour (z : Fin d → ℤ) : Colour := fun i ↦
    ⟨(z i % (N : ℤ)).toNat, by
      have hN : (0 : ℤ) < N := by dsimp [N]; positivity
      have hn := Int.emod_nonneg (z i) hN.ne'
      have hl := Int.emod_lt_of_pos (z i) hN
      omega⟩
  let S (c : Colour) := s.filter fun z ↦ colour z = c
  let D (ω : ℤ → ShellField d) := √(∑ z ∈ s, a z ω ^ 2)
  have hD : Measurable[G] D :=
    (Finset.measurable_fun_sum s fun z hz ↦ (ha z hz).1.pow_const 2).sqrt
  have hc (i : Fin d) (c : Colour) :
      CondPsi2Le (fun ω ↦ ∑ z ∈ S c, Y z ω i) (fun ω ↦ √48 * D ω)
        G (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) := by
    let V (z : S c) := U z.val
    have hz (z : S c) : z.val ∈ s := (Finset.mem_filter.1 z.property).1
    have hmod (z z' : S c) (j : Fin d) :
        z.val j % (d + 3 : ℤ) = z'.val j % (d + 3 : ℤ) := by
      have hcol := ((Finset.mem_filter.1 z.property).2).trans
        ((Finset.mem_filter.1 z'.property).2).symm
      have e := congrArg (fun c : Colour ↦ (c j).val) hcol
      change (z.val j % (N : ℤ)).toNat = (z'.val j % (N : ℤ)).toNat at e
      have hN : (0 : ℤ) < N := by dsimp [N]; positivity
      have h1 := Int.emod_nonneg (z.val j) hN.ne'
      have h2 := Int.emod_nonneg (z'.val j) hN.ne'
      change z.val j % (N : ℤ) = z'.val j % (N : ℤ)
      omega
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
    have h := condPsi2Le_sum_shellColour M hM.2.2 k hG hind
      (fun z : S c ↦ z.val) Subtype.val_injective V (fun _ ↦ rfl) hmod Finset.univ
      (fun z ω ↦ L (Y z.val ω)) (fun z ↦ a z.val)
      (fun z _ ↦ L.continuous.measurable.comp (hY z.val (hz z)))
      (fun z _ ↦ condCentred_clm hG (hm z.val (hz z)).aestronglyMeasurable
        (ha z.val (hz z)) (h0 z.val (hz z)) L)
      (fun z _ ↦ (ha z.val (hz z)).mono
        (.of_forall fun ω ↦ PiLp.norm_apply_le (Y z.val ω) i) (ha z.val (hz z)).1
        (.of_forall fun _ ↦ le_rfl))
    have eY : (fun ω ↦ ∑ z : S c, L (Y z.val ω)) = fun ω ↦ ∑ z ∈ S c, Y z ω i := by
      funext ω
      rw [Finset.univ_eq_attach, Finset.sum_attach (S c) (fun z ↦ L (Y z ω))]
      rfl
    have ea : (fun ω ↦ √(48 * ∑ z : S c, a z.val ω ^ 2)) =
        fun ω ↦ √(48 * ∑ z ∈ S c, a z ω ^ 2) := by
      funext ω
      rw [Finset.univ_eq_attach, Finset.sum_attach (S c) (fun z ↦ a z ω ^ 2)]
    rw [eY, ea] at h
    refine h.mono (.of_forall fun _ ↦ le_rfl) (hD.const_mul _) (.of_forall fun ω ↦ ?_)
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 48)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
      (by norm_num))
  have hs (i : Fin d) : CondPsi2Le (fun ω ↦ ∑ z ∈ s, Y z ω i) (fun ω ↦ B * D ω)
      G (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) := by
    have h := condPsi2Le_sum hG Finset.univ
      (X := fun (c : Colour) ω ↦ ∑ z ∈ S c, Y z ω i)
      (fun c _ ↦ (Finset.measurable_fun_sum (S c) fun z hz ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hm z (Finset.mem_filter.1 hz).1)
        ).aestronglyMeasurable) (fun c _ ↦ hc i c)
    simpa only [S, Finset.sum_fiberwise_eq_sum_filter, Finset.filter_true,
      Finset.mem_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B, mul_assoc] using h
  have hs' (i : Fin d) : CondPsi2Le (fun ω ↦ (PiLp.single 2 i (∑ z ∈ s, Y z ω i) : EuclideanSpace ℝ (Fin d)))
      (fun ω ↦ B * D ω) G (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) :=
    (hs i).mono (.of_forall fun ω ↦ (PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) i (∑ z ∈ s, Y z ω i)).le) (hs i).1
      (.of_forall fun _ ↦ le_rfl)
  have hv := condPsi2Le_sum hG Finset.univ
    (X := fun (i : Fin d) ω ↦ PiLp.single 2 i (∑ z ∈ s, Y z ω i))
    (fun i _ ↦ ((show Continuous (fun t : ℝ ↦ (PiLp.single 2 i t : EuclideanSpace ℝ (Fin d))) from
      (isometry_iff_dist_eq.2 (PiLp.dist_single_same 2 (fun _ : Fin d ↦ ℝ) i)).continuous
      ).measurable.comp
      (Finset.measurable_fun_sum s fun z hz ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hm z hz))).aestronglyMeasurable)
    (fun i _ ↦ hs' i)
  have he (ω : ℤ → ShellField d) :
      ∑ i : Fin d, PiLp.single 2 i (∑ z ∈ s, Y z ω i) = ∑ z ∈ s, Y z ω := by
    apply PiLp.ext
    intro i
    simp
  refine hv.mono (.of_forall fun ω ↦ (congrArg norm (he ω)).ge) (hD.const_mul _)
    (.of_forall fun ω ↦ ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)

open AnomalousScaling.SubGaussian in
private theorem condPsi2Le_bot_iff {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → E} (hY : Measurable Y)
    {a : ℝ} (ha : 0 ≤ a) :
    CondPsi2Le Y (fun _ ↦ a) ⊥ μ ↔ psi2Norm Y μ ≤ ENNReal.ofReal a := by
  have hΦ : StronglyMeasurable[(@MeasurableSpace.prod Ω Ω ⊥ inferInstance)]
      fun p : Ω × Ω ↦ Y p.2 := (hY.comp measurable_snd).stronglyMeasurable
  simpa only [id_eq, measurable_const, ha, true_and, Filter.eventually_const]
    using (condPsi2Le_comp_iff bot_le measurable_id (indep_bot_left (μ := μ) _) hΦ
      (a := fun _ ↦ a))

open AnomalousScaling.SubGaussian in
/-- Unconditional vector concentration for the finite lattice sum in AZ Lemma 5.9(b). -/
theorem exists_psi2Norm_latticeShellSum (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (s : Finset (Fin d → ℤ))
        (Y : (Fin d → ℤ) → (ℤ → ShellField d) → EuclideanSpace ℝ (Fin d))
        (a : (Fin d → ℤ) → ℝ),
      (∀ z ∈ s, Measurable[MeasurableSpace.comap (fun (ω : ℤ → ShellField d)
        (x : cube ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) (k + 1)) ↦ ω k x) inferInstance] (Y z)) →
      (∀ z ∈ s, ∫ ω, Y z ω ∂M.P.toMeasure = 0) →
      (∀ z ∈ s, 0 ≤ a z ∧ psi2Norm (Y z) M.P.toMeasure ≤ ENNReal.ofReal (a z)) →
      psi2Norm (fun ω ↦ ∑ z ∈ s, Y z ω) M.P.toMeasure ≤
        ENNReal.ofReal (C * √(∑ z ∈ s, a z ^ 2)) := by
  obtain ⟨C, hC, h⟩ := exists_condPsi2Le_latticeShellSum d
  refine ⟨C, hC, ?_⟩
  intro M γ cstar hM k s Y a hY h0 ha
  have hm (z) (hz : z ∈ s) : Measurable (Y z) := by
    refine (hY z hz).mono (Measurable.comap_le ?_) le_rfl
    exact Measurable.of_eval fun x ↦
      (ShellField.continuous_eval x.val).measurable.comp (measurable_pi_apply k)
  have hc (z) (hz : z ∈ s) : CondCentred (Y z) ⊥ M.P.toMeasure := by
    intro t ht _
    rcases MeasurableSpace.measurableSet_bot_iff.1 ht with rfl | rfl
    · exact setIntegral_empty
    · rw [setIntegral_univ]
      exact h0 z hz
  have hh := h M γ cstar hM k ⊥ bot_le (indep_bot_left _) s Y (fun z _ ↦ a z)
    (fun z hz ↦ (hY z hz).mono le_sup_right le_rfl) hc
    (fun z hz ↦ (condPsi2Le_bot_iff (hm z hz) (ha z hz).1).2 (ha z hz).2)
  exact (condPsi2Le_bot_iff (Finset.measurable_fun_sum s hm) (by positivity)).1 hh

end AnomalousScaling.Prelim.Shell
