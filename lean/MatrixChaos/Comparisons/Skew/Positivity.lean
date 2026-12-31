module

public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Comparisons.Skew.TwoPoint
import MatrixChaos.Comparisons.CompDiv.Pairing
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.exists_isJointVersion_sepChaos
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.SatisfiesK2_nonneg
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Separable.KernelEst.Log
import MatrixChaos.Separable.Mart.Fubini
import MatrixChaos.Separable.Mart.Moments
import MatrixChaos.Separable.Version.Martingale
import Mathlib.MeasureTheory.Integral.Prod

/-! # Positivity of the second moment of the skew pairings of the separable chaos

Source: *Matrix multiplicative chaos*, Theorem 5.4(i), proof at
`sections/11-pf-comparisons.tex:34-45`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Comparisons

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `E[⟨φ J, M⟩²] > 0` for the limit `M` of the separable chaos, `J ∈ so(d)` nonzero and
`φ ≥ 0` a nonzero test function. -/
theorem integral_sq_matPairing_skew_pos (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ₀) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) {J : Matrix (Fin d) (Fin d) ℝ} (hJ : Jᵀ = -J) (hJ0 : J ≠ 0)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ : φ ≠ 0) :
    Integrable (fun ω => matPairing (fun i j => J i j • φ) (M ω) ^ 2) P ∧
      0 < ∫ ω, matPairing (fun i j => J i j • φ) (M ω) ^ 2 ∂P := by
  have hk1 : SatisfiesK1 k₀ := hk₀.satisfiesK1 hd
  have hk01 : k₀ 0 = 1 := hk₀.apply_zero hd
  obtain ⟨E', -, hE'⟩ := exists_isJointVersion_sepChaos hd hS hΩ hne hk1 hk01 hX β
  set Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    fun i j => J i j • φ with hΦ
  set W : Ω → ℝ := fun ω => matPairing Φ (M ω) with hW
  -- the scalar field `J : E_t(x)` and its pairing with `φ`
  let f (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ := ∑ i, ∑ j, J i j * E' t ω x i j
  let Z (t : ℝ≥0) (ω : Ω) : ℝ := ∫ x, φ x * f t x ω
  have hZ (t : ℝ≥0) (ω : Ω) : funPairing (testMatrix Φ) (E' t ω) = Z t ω := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [frob_eq_sum_entries, f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change J i j * φ x * E' t ω x i j = φ x * (J i j * E' t ω x i j)
    ring
  have hφm : Measurable φ := φ.contDiff.continuous.measurable
  have hφi : Integrable φ :=
    φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hfm (t : ℝ≥0) : Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω => f t p.1 p.2 :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (Separable.sepMart_measurable_entry hE' t i j).const_mul _
  have hfL (t : ℝ≥0) (x) : MemLp (f t x) 2 P := memLp_skew_entrySum hE' J t x
  have htwo (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) : ∫ ω, f t x ω * f t y ω ∂P =
      (∑ i, ∑ j, J i j ^ 2) * skewProfile d σS2 σΩ2 (β ^ 2 * kernelK k₀ t x y) :=
    integral_skew_entrySum_mul hd hS hΩ hne hk1 hk01 hE' hJ t x y
  let C (t : ℝ≥0) : ℝ := (∑ i, ∑ j, J i j ^ 2) * skewProfile d σS2 σΩ2 (β ^ 2 * t)
  have hsq (t : ℝ≥0) (x) : ∫ ω, f t x ω ^ 2 ∂P = C t := by
    have hK : kernelK k₀ t x x = t := by simp [kernelK, hk01]
    simp only [pow_two, htwo, hK, C]
  have hY (t : ℝ≥0) : Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω => φ p.1 * f t p.1 p.2 :=
    (hφm.comp measurable_fst).mul (hfm t)
  have hYi (t : ℝ≥0) : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × Ω => φ p.1 * f t p.1 p.2) (volume.prod P) := by
    refine (integrable_prod_iff (hY t).aestronglyMeasurable).2
      ⟨.of_forall fun x => ((hfL t x).integrable one_le_two).const_mul (φ x), ?_⟩
    refine (hφi.norm.mul_const (1 + C t)).mono'
      (hY t).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_mul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (integral_mono ((hfL t x).integrable one_le_two).norm
      ((integrable_const 1).add (hfL t x).integrable_sq) fun ω => ?_).trans_eq ?_
    · rw [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_abs (f t x ω), sq_nonneg (|f t x ω| - 1), abs_nonneg (f t x ω)]
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const 1) (hfL t x).integrable_sq, integral_const,
        probReal_univ, one_smul, hsq]
  have hmart : Martingale Z
      (augmentedFiltration P X fun t => measurable_pi_iff.2 (hX.measurable t)) P := by
    refine Separable.sepMart_martingale_integral (μ := volume)
      (Y := fun x t ω => φ x * f t x ω) _ (fun _ => le_sup_right) hY hYi (.of_forall fun x => ?_)
    set ℱ := augmentedFiltration P X fun t => measurable_pi_iff.2 (hX.measurable t)
    have h (i j : Fin d) : Martingale (fun t ω => E' t ω x i j) ℱ P :=
      Separable.sepChaos_entry_martingale hX hk01 β x
        (Y := fun t ω => E' t ω x) (fun t => (hE'.1 t).comp measurable_prodMk_right)
        (fun t => hE'.2 t x) i j
    have hadd (g : Fin d → ℝ≥0 → Ω → ℝ) (hg : ∀ i, Martingale (g i) ℱ P) :
        Martingale (∑ i, g i) ℱ P :=
      Finset.sum_induction g (fun u => Martingale u ℱ P) (fun _ _ => Martingale.add)
        (martingale_zero _ _ _) fun i _ => hg i
    have hsum := hadd _ fun i => hadd _ fun j => (h i j).smul (J i j)
    convert hsum.smul (φ x) using 1
    funext t ω
    simp only [f, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  -- Fubini for the second moment
  let g (t : ℝ≥0) (p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ω) : ℝ :=
    (φ p.1.1 * f t p.1.1 p.2) * (φ p.1.2 * f t p.1.2 p.2)
  have hg (t : ℝ≥0) : Integrable (g t) ((volume.prod volume).prod P) := by
    have hgm : Measurable (g t) :=
      ((hY t).comp (measurable_fst.fst.prodMk measurable_snd)).mul
        ((hY t).comp (measurable_fst.snd.prodMk measurable_snd))
    have he (x y : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
        (φ x * f t x ω) * (φ y * f t y ω) = (φ x * φ y) * (f t x ω * f t y ω) :=
      mul_mul_mul_comm _ _ _ _
    have hint (x y) : Integrable (fun ω => f t x ω * f t y ω) P :=
      (hfL t x).integrable_mul (hfL t y)
    refine (integrable_prod_iff hgm.aestronglyMeasurable).2
      ⟨.of_forall fun z => by simpa only [g, he] using (hint z.1 z.2).const_mul _, ?_⟩
    refine ((hφi.norm.mul_prod hφi.norm).mul_const (C t)).mono'
      hgm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [g, he, norm_mul (φ z.1 * φ z.2), integral_const_mul]
    rw [norm_mul (φ z.1)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (integral_mono (hint z.1 z.2).norm
      (((hfL t z.1).integrable_sq.add (hfL t z.2).integrable_sq).div_const 2)
      fun ω => ?_).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
      nlinarith [sq_abs (f t z.1 ω), sq_abs (f t z.2 ω),
        sq_nonneg (|f t z.1 ω| - |f t z.2 ω|)]
    · simp only [Pi.add_apply]
      rw [integral_div, integral_add (hfL t z.1).integrable_sq (hfL t z.2).integrable_sq,
        hsq, hsq, add_self_div_two]
  have hZsq (t : ℝ≥0) (ω : Ω) : Z t ω ^ 2 = ∫ z, g t (z, ω) ∂volume.prod volume := by
    rw [pow_two]
    exact (integral_prod_mul (fun x => φ x * f t x ω) fun y => φ y * f t y ω).symm
  have hZm (t : ℝ≥0) : AEStronglyMeasurable (Z t) P := (hmart.integrable t).aestronglyMeasurable
  have hZL (t : ℝ≥0) : MemLp (Z t) 2 P := by
    refine (memLp_two_iff_integrable_sq (hZm t)).2 ?_
    simp only [hZsq]
    exact (hg t).integral_prod_right
  -- positivity at `t = 1`
  have hpos : 0 < ∫ ω, Z 1 ω ^ 2 ∂P := by
    let H (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
      φ z.1 * φ z.2 * ((∑ i, ∑ j, J i j ^ 2) *
        skewProfile d σS2 σΩ2 (β ^ 2 * kernelK k₀ 1 z.1 z.2))
    have hH : ∫ ω, Z 1 ω ^ 2 ∂P = ∫ z, H z ∂volume.prod volume := by
      simp only [hZsq]
      rw [← integral_integral_swap (f := fun z ω => g 1 (z, ω)) (hg 1)]
      refine integral_congr_ae (.of_forall fun z => ?_)
      have he (ω : Ω) : g 1 (z, ω) = (φ z.1 * φ z.2) * (f 1 z.1 ω * f 1 z.2 ω) :=
        mul_mul_mul_comm _ _ _ _
      simp only [he, integral_const_mul, htwo, H]
    have hJsq : 0 < ∑ i, ∑ j, J i j ^ 2 := by
      obtain ⟨i, j, hij⟩ : ∃ i j, J i j ≠ 0 := by
        by_contra h
        push Not at h
        exact hJ0 (Matrix.ext h)
      refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        ⟨i, Finset.mem_univ _, ?_⟩
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hij⟩
    have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
    have hprofile {r : ℝ} (hr : 0 ≤ r) : 0 ≤ skewProfile d σS2 σΩ2 r := by
      rcases hr.eq_or_lt with h | h
      · rw [← h, skewProfile_zero]
      · exact (skewProfile_pos hd hS hΩ hne h).le
    have hKnn (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ kernelK k₀ 1 x y :=
      intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun _ _ => hk₀.nonneg hd _
    obtain ⟨x₀, hx₀⟩ : ∃ x, φ x ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ (DFunLike.ext _ _ h)
    have hcont : Continuous H := by
      have hK : Continuous fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          kernelK k₀ 1 z.1 z.2 :=
        (Separable.continuous_kernelK hk1.1).comp
          (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
      have hφc : Continuous φ := φ.contDiff.continuous
      unfold H skewProfile
      fun_prop
    have hsupp : HasCompactSupport H := by
      refine HasCompactSupport.intro (φ.hasCompactSupport.prod φ.hasCompactSupport) fun z hz => ?_
      rcases not_and_or.1 (fun h => hz (Set.mem_prod.2 h)) with h | h
      · simp [H, image_eq_zero_of_notMem_tsupport h]
      · simp [H, image_eq_zero_of_notMem_tsupport h]
    have hnn : 0 ≤ H := fun z =>
      mul_nonneg (mul_nonneg (hφ0 _) (hφ0 _))
        (mul_nonneg hJsq.le (hprofile (mul_nonneg hβ2.le (hKnn _ _))))
    have h0 : H (x₀, x₀) ≠ 0 := by
      have hK : kernelK k₀ 1 x₀ x₀ = 1 := by simp [kernelK, hk01]
      have hφx : 0 < φ x₀ := (hφ0 x₀).lt_of_ne' hx₀
      refine (mul_pos (mul_pos hφx hφx) (mul_pos hJsq ?_)).ne'
      rw [hK, mul_one]
      exact skewProfile_pos hd hS hΩ hne hβ2
    rw [hH]
    exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hsupp hnn h0
  -- `L²` convergence of the pairings to `⟨φ J, M⟩`
  have hlim : Tendsto (fun t => eLpNorm (Z t - W) 2 P) atTop (𝓝 0) := by
    change Tendsto (fun t => eLpNorm (fun ω => Z t ω - W ω) 2 P) atTop (𝓝 0)
    simpa only [hZ, W] using
      tendsto_eLpNorm_funPairing_sub_matPairing hX hE' hM Φ
  have hWL : MemLp W 2 P := by
    obtain ⟨t, ht⟩ := (hlim.eventually_lt_const zero_lt_one).exists
    have h : MemLp (Z t - W) 2 P := ht.trans ENNReal.one_lt_top
    have := (hZL t).sub h
    rwa [sub_sub_cancel] at this
  have hmono : eLpNorm (Z 1) 2 P ≤ eLpNorm W 2 P := by
    have h : Tendsto (fun t => eLpNorm (Z t - W) 2 P + eLpNorm W 2 P) atTop
        (𝓝 (0 + eLpNorm W 2 P)) := hlim.add_const _
    rw [zero_add] at h
    refine ge_of_tendsto h ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    calc eLpNorm (Z 1) 2 P
        = eLpNorm (P[Z t | augmentedFiltration P X
            (fun t => measurable_pi_iff.2 (hX.measurable t)) 1]) 2 P :=
          eLpNorm_congr_ae (hmart.condExp_ae_eq ht).symm
      _ ≤ eLpNorm (Z t) 2 P := eLpNorm_condExp_le_eLpNorm _ one_le_two
      _ = eLpNorm ((Z t - W) + W) 2 P := by rw [sub_add_cancel]
      _ ≤ _ := eLpNorm_add_le one_le_two
  refine ⟨hWL.integrable_sq, (integral_nonneg fun _ => sq_nonneg _).lt_of_ne fun h => ?_⟩
  have hW0 : W =ᵐ[P] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hWL.integrable_sq).1
      h.symm] with ω hω
    exact sq_eq_zero_iff.1 hω
  rw [eLpNorm_congr_ae hW0, eLpNorm_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff two_ne_zero] at hmono
  refine hpos.ne' (integral_eq_zero_of_ae ?_)
  filter_upwards [hmono] with ω hω
  simp [hω]

end MatrixChaos.Comparisons
