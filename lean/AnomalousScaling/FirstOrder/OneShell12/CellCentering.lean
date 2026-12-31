module

public import AnomalousScaling.Common.SubGaussian.Cond.Hoeffding
public import AnomalousScaling.TwoLevel.Defs.Partition
public import Algsuperdiff.Section3.Model
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.Root.CountA.Cover
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.B12.ShellCentering
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Algsuperdiff.Section3.Provider.BadEvents.LocalMeasurability
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Mathlib.MeasureTheory.Integral.Prod

/-! # Centring of a partition cell

The conditional mean-zero assertion for each cell integral in AZ 13:306.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SubGaussian AnomalousScaling.TwoLevel DivergenceFormProcess.Decay
open scoped Matrix.Norms.Elementwise ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

private theorem skewFieldDiv_negate_shell (j : ShellField d) (x : Vec d) :
    skewFieldDiv (fun z ↦ ShellField.negate j z) x = -skewFieldDiv (fun z ↦ j z) x := by
  ext i
  rw [Pi.neg_apply, skewFieldDiv_apply, skewFieldDiv_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [ShellField.negate_apply, Matrix.neg_apply, euclideanCoordDeriv, fderiv_fun_neg,
    neg_apply]

theorem partitionShell_negate (j : ShellField d) (k : ℤ) (y : Fin d → ℤ) :
    partitionShell (ShellField.negate j) k y = -partitionShell j k y := by
  funext x
  simp only [partitionShell, Pi.neg_apply]
  rw [skewFieldDiv_negate_shell, ShellField.negate_apply, neg_matVecMul, smul_neg, neg_sub_neg, neg_sub]

private theorem measurable_partitionShell_eval_of_entries {m : MeasurableSpace (ShellField d)}
    (k : ℤ) (y : Fin d → ℤ) (x : Vec d)
    (hval : ∀ i j, Measurable[m] fun J : ShellField d ↦ J x i j)
    (hder : ∀ i b, Measurable[m] fun J : ShellField d ↦
      ShellField.deriv J x (basisVec b) b i) :
    Measurable[m] (fun j : ShellField d ↦ partitionShell j k y x) := by
  let : MeasurableSpace (ShellField d) := m
  refine measurable_pi_iff.2 fun i ↦ ?_
  have hd (b : Fin d) : Measurable fun j : ShellField d ↦
      euclideanCoordDeriv b (fun z ↦ j z b i) x := by
    have h (j : ShellField d) :
        euclideanCoordDeriv b (fun z ↦ j z b i) x =
          ShellField.deriv j x (basisVec b) b i := by
      let L : Mat d →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ b i)
      have hd' := L.hasFDerivAt.comp x (ShellField.hasFDerivAt j x)
      exact congrArg (fun D : Vec d →L[ℝ] ℝ ↦ D (basisVec b)) hd'.fderiv
    simp_rw [h]
    exact hder i b
  have hs : Measurable fun j : ShellField d ↦ skewFieldDiv (fun z ↦ j z) x i := by
    simp only [skewFieldDiv_apply]
    exact Finset.measurable_fun_sum _ fun b _ ↦ hd b
  simp only [partitionShell, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine (hs.const_mul _).sub ?_
  change Measurable (fun j : ShellField d ↦
    ∑ a, j x i a * euclideanGradient (partitionBump k y) x a)
  exact Finset.measurable_fun_sum _ fun a _ ↦ (hval i a).mul_const _

private theorem measurable_partitionShell_eval (k : ℤ) (y : Fin d → ℤ) (x : Vec d) :
    Measurable (fun j : ShellField d ↦ partitionShell j k y x) := by
  refine measurable_partitionShell_eval_of_entries k y x (ShellField.measurable_eval_entry x) ?_
  intro i b
  let L : Mat d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ b i)
  exact (L.continuous.comp (((ContinuousLinearMap.apply ℝ (Mat d) (basisVec b)).continuous).comp
    (ShellField.continuous_eval_deriv x))).measurable

private theorem measurable_partitionShell_eval_on_open {U : Set (Vec d)} (hU : IsOpen U)
    (k : ℤ) (y : Fin d → ℤ) (x : U) :
    Measurable[MeasurableSpace.comap (fun j : ShellField d ↦ fun z : U ↦ j z) inferInstance]
      (fun j : ShellField d ↦ partitionShell j k y x) := by
  let J := MeasurableSpace.comap (fun j : ShellField d ↦ fun z : U ↦ j z) inferInstance
  let : MeasurableSpace (ShellField d) := J
  have hval (z : U) (i b : Fin d) : Measurable fun j : ShellField d ↦ j z i b :=
    (measurable_pi_apply b).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply z).comp (comap_measurable (fun j : ShellField d ↦ fun z : U ↦ j z))))
  refine measurable_partitionShell_eval_of_entries k y x (hval x) ?_
  intro i b
  let v : Vec d := basisVec b
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x x.2
  let a := r / (‖v‖ + 1)
  have ha : 0 < a := div_pos hr (by positivity)
  let ρ (n : ℕ) := a * (1 / ((n : ℝ) + 1))
  have hρ (n : ℕ) : 0 < ρ n := mul_pos ha (by positivity)
  have hlim : Tendsto ρ atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a
  have hx (n : ℕ) : (x : Vec d) + ρ n • v ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hρ n).le]
    have h₁ : ρ n ≤ a := by
      simpa only [ρ, mul_one] using mul_le_mul_of_nonneg_left
        (div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n))
          (by positivity)) ha.le
    refine (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans_lt ?_
    dsimp only [a]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith only [hr]
  have hm (n : ℕ) : Measurable fun j : ShellField d ↦ (ρ n)⁻¹ *
      (j ((x : Vec d) + ρ n • v) b i - j x b i) :=
    ((hval ⟨_, hx n⟩ b i).sub (hval x b i)).const_mul _
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun j ↦ ?_)
  let L : Mat d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ b i)
  exact ((L.continuous.tendsto _).comp
    (Provider.BadEvents.tendsto_diffQuotient_deriv j x v (fun n ↦ (hρ n).ne') hlim)).congr
      (fun _ ↦ rfl)

private theorem measurable_partitionShell_pair (k : ℤ) (y : Fin d → ℤ) :
    Measurable (fun p : Vec d × ShellField d ↦ partitionShell p.2 k y p.1) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun j ↦ (AnomalousScaling.TwoLevel.chain_contDiff_partitionShell j k y).continuous)
    (measurable_partitionShell_eval k y)

private theorem stronglyMeasurable_cell_integral {Ω B X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace X] {ν : Measure X}
    [SFinite ν] {F : Ω × X → ℝ} {K : X × B → ℝ} (hF : Measurable F) (hK : Measurable K) :
    StronglyMeasurable fun p : Ω × B ↦ ∫ x, F (p.1, x) * K (x, p.2) ∂ν := by
  have hf : Measurable fun p : (Ω × B) × X ↦ F (p.1.1, p.2) :=
    hF.comp (measurable_fst.fst.prodMk measurable_snd)
  have hk : Measurable fun p : (Ω × B) × X ↦ K (p.2, p.1.2) :=
    hK.comp (measurable_snd.prodMk measurable_fst.snd)
  exact (hf.mul hk).stronglyMeasurable.integral_prod_right' (ν := ν)

private theorem measurable_partitionShell_coord (k : ℤ) (y : Fin d → ℤ) (i : Fin d) :
    Measurable fun p : Vec d × ShellField d ↦ partitionShell p.2 k y p.1 i :=
  (measurable_pi_apply i).comp (measurable_partitionShell_pair k y)

private theorem measurable_setIntegral_mul_of_subtype {E X : Type*}
    [MeasurableSpace E] [MeasurableSpace X] {ν : Measure X} {A : Set X}
    (hA : MeasurableSet A) (hfin : ν A ≠ ∞) {F : X → ℝ} (hF : Measurable F)
    {g : E → X → ℝ} (hg : Measurable fun p : E × A ↦ g p.1 p.2) :
    Measurable fun e ↦ ∫ x in A, F x * g e x ∂ν := by
  let νA : Measure A := Measure.comap Subtype.val ν
  have hνA : IsFiniteMeasure νA := by
    refine ⟨?_⟩
    rw [show νA Set.univ = (Measure.map Subtype.val νA) Set.univ from
        (Measure.map_apply measurable_subtype_coe MeasurableSet.univ).symm,
      map_comap_subtype_coe hA, Measure.restrict_apply_univ]
    exact hfin.lt_top
  have hf : Measurable fun p : E × A ↦ F p.2 :=
    hF.comp (measurable_subtype_coe.comp measurable_snd)
  have he (e : E) :
      ∫ x in A, F x * g e x ∂ν = ∫ x : A, F x * g e x ∂νA :=
    (integral_subtype_comap hA _).symm
  rw [funext he]
  exact ((hf.mul hg).stronglyMeasurable.integral_prod_right' (ν := νA)).measurable

private theorem measurable_partitionShell_coord_on_open {U : Set (Vec d)} (hU : IsOpen U)
    (k : ℤ) (y : Fin d → ℤ) (i : Fin d) :
    Measurable[(inferInstance : MeasurableSpace U).prod
      (MeasurableSpace.comap (fun j : ShellField d ↦ fun x : U ↦ j x) inferInstance)]
      (fun p : U × ShellField d ↦ partitionShell p.2 k y p.1 i) := by
  let : MeasurableSpace (ShellField d) :=
    MeasurableSpace.comap (fun j : ShellField d ↦ fun x : U ↦ j x) inferInstance
  let g (x : U) (j : ShellField d) : ℝ := partitionShell j k y x i
  refine measurable_uncurry_of_continuous_of_measurable (u := g) (fun j ↦ ?_) fun x ↦ ?_
  · exact (continuous_apply i).comp
      ((chain_contDiff_partitionShell j k y).continuous.comp continuous_subtype_val)
  · exact (measurable_pi_apply i).comp (measurable_partitionShell_eval_on_open hU k y x)

/-- A cell integral depends measurably only on the restriction of the shell to its open cell.
The scalar test factor is fixed here, as it is after conditioning on the other shells. -/
theorem measurable_partition_cell_integral_local (k : ℤ) (y : Fin d → ℤ) (i : Fin d)
    {A U : Set (Vec d)} (hU : IsOpen U) (hA : MeasurableSet A) (hfin : volume A ≠ ∞)
    (hsub : A ⊆ U) {F : Vec d → ℝ} (hF : Measurable F) :
    Measurable[MeasurableSpace.comap (fun j : ShellField d ↦ fun x : U ↦ j x) inferInstance]
      (fun j : ShellField d ↦ ∫ x in A, F x * partitionShell j k y x i) := by
  let J := MeasurableSpace.comap (fun j : ShellField d ↦ fun x : U ↦ j x) inferInstance
  let : MeasurableSpace (ShellField d) := J
  have hp : Measurable fun p : ShellField d × A ↦ partitionShell p.1 k y p.2 i := by
    as_aux_lemma =>
      let T : ShellField d × A → U × ShellField d :=
        fun p ↦ (⟨p.2.1, hsub p.2.2⟩, p.1)
      have hm : Measurable (fun x : A ↦ (⟨x.1, hsub x.2⟩ : U)) :=
        measurable_subtype_coe.subtype_mk
      have hT : Measurable T := (hm.comp measurable_snd).prodMk measurable_fst
      let R (p : U × ShellField d) : ℝ := partitionShell p.2 k y p.1 i
      have hR : Measurable R := measurable_partitionShell_coord_on_open hU k y i
      have hc : Measurable (R ∘ T) := Measurable.comp hR hT
      change Measurable (R ∘ T)
      exact hc
  exact @measurable_setIntegral_mul_of_subtype (ShellField d) (Vec d) J _ volume A hA hfin
    F hF (fun j x ↦ partitionShell j k y x i) hp

/-- The partition cell integral is jointly measurable in the scalar factor's parameter
and in the shell. -/
theorem stronglyMeasurable_partition_cell_integral {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (k : ℤ) (y : Fin d → ℤ) (i : Fin d) (A : Set (Vec d)) {F : Ω × Vec d → ℝ}
    (hF : Measurable F) :
    StronglyMeasurable fun p : Ω × ShellField d ↦ ∫ x in A, F (p.1, x) * partitionShell p.2 k y x i :=
  @stronglyMeasurable_cell_integral Ω (ShellField d) (Vec d) mΩ _ _ (volume.restrict A) _ _ _
    hF (measurable_partitionShell_coord k y i)

private theorem exists_psi2Norm_partition_cell_shellSize (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {K : Ω → ShellField d}, Measurable K →
      ∀ (M : ABKModel d) (k : ℤ),
        μ.map K = M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω k) → ∀ z : Vec d,
        psi2Norm (fun ω ↦ (Root.shellSize M.gamma k (cube z (k + 1)) (K ω)).toReal) μ ≤
          ENNReal.ofReal B := by
  obtain ⟨C, hC, HM⟩ := Root.eLpNorm_shellSize_le
  let D := √(Real.log (1 + ((3 : ℕ) ^ d : ℕ)))
  let B := C * (1 + D)
  refine ⟨4 * B, by dsimp only [B, D]; positivity, fun {Ω} [_] {μ} [_] {K} hK M k hlaw z ↦ ?_⟩
  let S := cube z (k + 1)
  let f := Root.shellSize M.gamma k S
  let X := fun ω ↦ (f (K ω)).toReal
  have hf : Measurable f := Root.measurable_shellSize _ _ _
  have hX : Measurable X := (hf.comp hK).ennreal_toReal
  have hcover := Root.exists_countA_cube_cover z (k + 1) k
  have hcard : (k + 1 - k).toNat = 1 := by omega
  rw [hcard, mul_one] at hcover
  obtain ⟨ctr, hcover⟩ := hcover
  have H (q : ℝ) (hq : 1 ≤ q) :
      eLpNorm' X q μ ≤ ENNReal.ofReal (B * √q) := by
    have hq0 := zero_lt_one.trans_le hq
    have hmap : eLpNorm (f ∘ K) (ENNReal.ofReal q) μ =
        eLpNorm (f ∘ fun ω : ℤ → ShellField d ↦ ω k) (ENNReal.ofReal q) M.P.toMeasure := by
      rw [← eLpNorm_map_measure hf.aestronglyMeasurable hK.aemeasurable, hlaw,
        eLpNorm_map_measure hf.aestronglyMeasurable (measurable_pi_apply k).aemeasurable]
    have he := eLpNorm_eq_eLpNorm' (p := ENNReal.ofReal q) (μ := μ)
      (by simp [hq0]) ENNReal.ofReal_ne_top hX.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hq0.le] at he
    rw [← he]
    refine (eLpNorm_mono_enorm hX.aestronglyMeasurable fun ω ↦ ?_).trans
      (hmap.le.trans ((HM d M k S _ ctr hcover q hq).trans ?_))
    · rw [show X ω = (f (K ω)).toReal from rfl, Real.enorm_of_nonneg ENNReal.toReal_nonneg,
        enorm_eq_self, Function.comp_apply]
      exact ENNReal.ofReal_toReal_le
    · apply ENNReal.ofReal_le_ofReal
      change C * (√q + D) ≤ B * √q
      have hd : D ≤ D * √q := by
        apply le_mul_of_one_le_right (Real.sqrt_nonneg _)
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq
      rw [show B * √q = C * (√q + D * √q) by dsimp only [B]; ring]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hd _) (zero_le_one.trans hC)
  refine (psi2Norm_le_iSup_moments hX.aestronglyMeasurable).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
  apply mul_le_mul_right
  refine iSup₂_le fun q hq ↦ (mul_le_mul_right (H q hq) _).trans_eq ?_
  have hq0 := zero_lt_one.trans_le hq
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hq0.le _),
    Real.rpow_neg hq0.le, ← Real.sqrt_eq_rpow]
  congr 1
  rw [mul_left_comm, inv_mul_cancel₀ (Real.sqrt_pos.2 hq0).ne', mul_one]

private theorem partition_cell_integral_abs_le {A : Set (Vec d)} (hA : MeasurableSet A)
    {x : Vec d} {k : ℤ} (hsub : A ⊆ cube x (k + 1))
    (j : ShellField d) (y : Fin d → ℤ) (i : Fin d) {F : Vec d → ℝ}
    (hF : IntegrableOn F A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p : Vec d, Book.Ch02.vecNorm (partitionShell j k y p) ≤
      C * (3 : ℝ) ^ (-k) * Root.shellWeight k j p) :
    |∫ p in A, F p * partitionShell j k y p i| ≤
      (C * (3 : ℝ) ^ (-k) * (∫ p in A, |F p|)) *
        (Root.shellSize 0 k (cube x (k + 1)) j).toReal := by
  let B := C * (3 : ℝ) ^ (-k) * (Root.shellSize 0 k (cube x (k + 1)) j).toReal
  have hb : 0 ≤ B := by dsimp only [B]; positivity
  have hFabs : IntegrableOn (fun p ↦ |F p|) A := hF.abs
  have h := norm_integral_le_of_norm_le (hFabs.const_mul B) (f := fun p ↦ F p * partitionShell j k y p i)
    ((ae_restrict_mem hA).mono fun p hp ↦ ?_)
  · change |∫ p in A, F p * partitionShell j k y p i| ≤ _ at h
    rw [integral_const_mul] at h
    exact h.trans_eq (by dsimp only [B]; ring)
  · rw [Real.norm_eq_abs, abs_mul, mul_comm B]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      _ ≤ Book.Ch02.vecNorm (partitionShell j k y p) := AnomalousScaling.compare_abs_le_vecNorm _ _
      _ ≤ _ := (hbound p).trans (mul_le_mul_of_nonneg_left
        (chain_shellWeight_le k j (cube_isDomain x (k + 1)).2.1 (hsub hp)) (by positivity))

/-- The sub-Gaussian bound for the cell integral with the other data fixed. -/
theorem exists_psi2Norm_partition_cell (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (M : ABKModel d) (k : ℤ) {K : Ω → ShellField d}, Measurable K →
      μ.map K = M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω k) →
      ∀ (y : Fin d → ℤ) (i : Fin d) (A : Set (Vec d)),
        MeasurableSet A → A ⊆ cube (latticePt k y) (k + 1) →
        ∀ {F : Vec d → ℝ}, IntegrableOn F A →
          psi2Norm (fun ω ↦ ∫ x in A, F x * partitionShell (K ω) k y x i) μ ≤
            ENNReal.ofReal
              (C * (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ)) * (∫ x in A, |F x|)) := by
  obtain ⟨B, hB, HB⟩ := exists_psi2Norm_partition_cell_shellSize d
  obtain ⟨D, hD, HD⟩ := chain_partitionShell_pointwise d
  refine ⟨D * B, mul_pos hD hB, ?_⟩
  intro Ω mΩ μ _ M k K hK hlaw y i A hA hsub F hFi
  let a := (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ))
  have ha : 0 ≤ a := Real.rpow_nonneg zero_le_three _
  have hI0 : 0 ≤ ∫ x in A, |F x| := integral_nonneg fun _ ↦ abs_nonneg _
  let S := cube (latticePt k y) (k + 1)
  let X (ω' : Ω) := (Root.shellSize M.gamma k S (K ω')).toReal
  let b := D * a * (∫ x in A, |F x|)
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have hn (j : ShellField d) : (Root.shellSize 0 k S j).toReal =
      (3 : ℝ) ^ (M.gamma * (k : ℝ)) * (Root.shellSize M.gamma k S j).toReal := by
    simp only [Root.shellSize, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_three _)]
    rw [← mul_assoc, ← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hpt (ω' : Ω) : ‖∫ x in A, F x * partitionShell (K ω') k y x i‖ ≤ ‖b • X ω'‖ := by
    have hh := partition_cell_integral_abs_le hA hsub (K ω') y i hFi hD.le
      (fun p ↦ (HD (K ω') k y p).1)
    rw [hn] at hh
    rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hb0,
      Real.norm_of_nonneg (ENNReal.toReal_nonneg (a := Root.shellSize M.gamma k S (K ω')))]
    refine hh.trans_eq ?_
    have he : a = (3 : ℝ) ^ (-k) * (3 : ℝ) ^ (M.gamma * (k : ℝ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add three_pos]
      push_cast
      exact congrArg (fun t : ℝ ↦ (3 : ℝ) ^ t)
        (show (M.gamma - 1) * (k : ℝ) = -(k : ℝ) + M.gamma * (k : ℝ) by ring)
    dsimp only [b, X]
    rw [he]
    ring
  refine (psi2Norm_mono_ae (.of_forall hpt)).trans ?_
  rw [psi2Norm_const_smul, abs_of_nonneg hb0]
  refine (mul_le_mul_right (@HB Ω mΩ μ _ K hK M k hlaw (latticePt k y)) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hb0]
  congr 1
  dsimp only [b]
  ring


end AnomalousScaling.FirstOrder
