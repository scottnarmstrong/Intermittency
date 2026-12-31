module

public import MatrixChaos.Frozen.Defs.kernelK
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MatrixChaos.Separable.KernelEst.Log
import MatrixChaos.Separable.KernelEst.Integrability
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! # Divergence of the second moment when `α ≥ d`

For `α ≥ d` and a bounded Borel `f` with bounded support which is not a.e. zero,
`∬ f(x) f(y) e^{α K_t(x, y)} → ∞` as `t → ∞` (`sections/08-pf-separable.tex:37`,
Theorem 4.4(ii)). Only (K1) with `κ₀ = 1` is used. -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

namespace MatrixChaos.Separable

variable {d : ℕ}

/-- `∫_{B(0,δ)} (|z| ∨ e^{-t})^{-α} dz → ∞` as `t → ∞` if `α ≥ d`. -/
private theorem tendsto_integral_ball_max_rpow_atTop (hd : 1 ≤ d) {α δ : ℝ} (hα : (d : ℝ) ≤ α)
    (hδ : 0 < δ) :
    (∀ t : ℝ≥0, IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) =>
        (max ‖z‖ (Real.exp (-t))) ^ (-α)) (ball 0 δ)) ∧
      Tendsto (fun t : ℝ≥0 => ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        (max ‖z‖ (Real.exp (-t))) ^ (-α)) atTop atTop := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hα0 : 0 ≤ α := (Nat.cast_nonneg d).trans hα
  set g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t z => (max ‖z‖ (Real.exp (-t))) ^ (-α) with hg
  have hpos : ∀ (t : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)), 0 < max ‖z‖ (Real.exp (-t)) :=
    fun t z => lt_max_of_lt_right (Real.exp_pos _)
  have hg0 : ∀ t z, 0 ≤ g t z := fun t z => Real.rpow_nonneg (hpos t z).le _
  have hgm : ∀ t, Measurable (g t) := fun t => by simp only [hg]; fun_prop
  have hmono : ∀ z, Monotone fun t => g t z := fun z s t hst =>
    Real.rpow_le_rpow_of_nonpos (hpos t z)
      (max_le_max le_rfl (Real.exp_le_exp.2 (neg_le_neg (NNReal.coe_le_coe.2 hst))))
      (neg_nonpos.2 hα0)
  have hint : ∀ t, IntegrableOn (g t) (ball 0 δ) := fun t => by
    refine IntegrableOn.of_bound measure_ball_lt_top (hgm t).aestronglyMeasurable
      (Real.exp (-t) ^ (-α)) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hg0 t z)]
    exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (le_max_right _ _) (neg_nonpos.2 hα0)
  refine ⟨hint, tendsto_atTop_atTop_of_monotone
    (fun s t hst => integral_mono (hint s) (hint t) fun z => hmono z hst) fun M => ?_⟩
  by_contra! hM
  -- a uniform bound would make `|z|^{-α}` integrable on the ball
  have hlim : ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume.restrict (ball 0 δ),
      ENNReal.ofReal (‖z‖ ^ (-α)) = ⨆ n : ℕ, ENNReal.ofReal (g n z) := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : EuclideanSpace ℝ (Fin d)))]
      with z hz
    refine (iSup_eq_of_tendsto (fun a b hab => ENNReal.ofReal_le_ofReal
      (hmono z (Nat.cast_le.2 hab))) (tendsto_const_nhds.congr' ?_)).symm
    have h0 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    filter_upwards [h0.eventually_le_const (norm_pos_iff.2 hz)] with n hn
    simp only [hg, NNReal.coe_natCast, max_eq_left hn]
  have hle : ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ENNReal.ofReal (‖z‖ ^ (-α))
      ≤ ENNReal.ofReal M := by
    rw [lintegral_congr_ae hlim, lintegral_iSup (fun n => (hgm n).ennreal_ofReal)
      fun a b hab z => ENNReal.ofReal_le_ofReal (hmono z (Nat.cast_le.2 hab))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (.of_forall (hg0 n))]
    exact ENNReal.ofReal_le_ofReal (hM n).le
  have hbad : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ (-α)) (ball 0 δ) :=
    (lintegral_ofReal_ne_top_iff_integrable
      (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin d) =>
        ‖z‖ ^ (-α)).aestronglyMeasurable
      (.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  exact absurd ((integrableOn_ball_norm_rpow_neg_iff hd hδ α).1 hbad) (not_lt.2 hα)

/-- The autocorrelation `F(z) = ∫ f(x) f(x + z) dx` of a square integrable `f` is continuous
at `0`. -/
private theorem tendsto_autocorr_zero {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2) :
    Tendsto (fun z => ∫ x, f x * f (x + z)) (𝓝 0) (𝓝 (∫ x, f x * f x)) := by
  let T : EuclideanSpace ℝ (Fin d) → C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) :=
    fun z => ⟨fun x => x + z, by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T
    (continuous_snd.add continuous_fst)
  have hTm : ∀ z, MeasurePreserving (T z) volume volume := fun z =>
    measurePreserving_add_right volume z
  have h := (tendsto_const_nhds (x := hf.toLp f) (f := 𝓝 0)).compMeasurePreservingLp
    (hT.tendsto 0) hTm (hTm 0) ENNReal.ofNat_ne_top
  have hrepr : ∀ z, inner ℝ (hf.toLp f) (Lp.compMeasurePreserving (T z) (hTm z) (hf.toLp f))
      = ∫ x, f x * f (x + z) := fun z => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp,
      Lp.coeFn_compMeasurePreserving (hf.toLp f) (hTm z),
      (hTm z).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp] with x h1 h2 h3
    rw [h2, h3, h1, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  have h' := (tendsto_const_nhds (x := hf.toLp f)).inner (𝕜 := ℝ) h
  simp only [hrepr, add_zero] at h'
  exact h'

/-- For `α ≥ d` and a bounded Borel `f` with bounded support which is not a.e. zero,
`∬ f(x) f(y) e^{α K_t(x, y)} dx dy → ∞` as `t → ∞`. -/
theorem tendsto_integral_integral_exp_kernelK_atTop (hd : 1 ≤ d)
    {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) {α : ℝ}
    (hα : (d : ℝ) ≤ α) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f))
    (hf0 : ¬ f =ᵐ[volume] 0) :
    Tendsto (fun t : ℝ≥0 => ∫ x, ∫ y, f x * f y * Real.exp (α * kernelK k₀ t x y))
      atTop atTop := by
  have hα0 : 0 ≤ α := (Nat.cast_nonneg d).trans hα
  obtain ⟨C, hC⟩ := hfb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨R, -, hR⟩ := hfs.exists_pos_norm_le
  have hsupp : ∀ x, f x ≠ 0 → ‖x‖ ≤ R := fun x hx => hR x hx
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun z => ∫ x, f x * f (x + z) with hF
  set κ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun t z => kernelK k₀ t (-z) 0 with hκ
  have hκc : ∀ t, Continuous fun z => Real.exp (α * κ t z) := fun t =>
    Real.continuous_exp.comp (continuous_const.mul ((continuous_kernelK hk₀.1).comp
      (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) =>
        (t, -z, (0 : EuclideanSpace ℝ (Fin d))))))
  -- `f ∈ L²`, hence `F` is continuous at `0` with `F 0 > 0`
  have hfL : MemLp f 2 := by
    have hind : (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator f = f :=
      indicator_eq_self.2 fun x hx => mem_closedBall_zero_iff.2 (hsupp x hx)
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    rw [← hind, memLp_indicator_iff_restrict measurableSet_closedBall]
    exact .of_bound hfm.aestronglyMeasurable C (.of_forall hC)
  have hF0 : 0 < F 0 := by
    have hi : Integrable fun x => f x * f x := by
      simpa only [pow_two] using hfL.integrable_sq
    simp only [hF, add_zero]
    refine (integral_nonneg fun x => mul_self_nonneg (f x)).lt_of_ne fun h => hf0 ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (f x)) hi).1
      h.symm] with x hx
    exact mul_self_eq_zero.1 hx
  have hFc : Tendsto F (𝓝 0) (𝓝 (F 0)) := by
    have h := tendsto_autocorr_zero hfL
    simpa only [hF, add_zero] using h
  obtain ⟨δ, hδ, hδ1, hFδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ z, ‖z‖ < δ → F 0 / 2 ≤ F z := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      (hFc.eventually_const_le (half_lt_self hF0))
    refine ⟨min ε (1 / 2), lt_min hε (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun z hz => h ?_⟩
    rw [dist_zero_right]
    exact hz.trans_le (min_le_left _ _)
  -- the change of variables `y = x + z`
  have hbound : ∀ x z, ‖f x * f (x + z)‖ ≤ C * C := fun x z => by
    rw [norm_mul]
    exact mul_le_mul (hC _) (hC _) (norm_nonneg _) hC0
  have hzero : ∀ x z, 2 * R < ‖z‖ → f x * f (x + z) = 0 := fun x z hz => by
    by_contra h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    have := norm_sub_le (x + z) x
    rw [add_sub_cancel_left] at this
    linarith [hsupp _ h1, hsupp _ h2]
  have hFm : StronglyMeasurable F :=
    StronglyMeasurable.integral_prod_right' (ν := volume)
      (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        f p.2 * f (p.2 + p.1))
      ((hfm.comp measurable_snd).mul
        (hfm.comp (measurable_snd.add measurable_fst))).stronglyMeasurable
  have hFi : Integrable F := by
    have hfi : Integrable f := by
      have hind : (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator f = f :=
        indicator_eq_self.2 fun x hx => mem_closedBall_zero_iff.2 (hsupp x hx)
      rw [← hind, integrable_indicator_iff measurableSet_closedBall]
      exact IntegrableOn.of_bound measure_closedBall_lt_top hfm.aestronglyMeasurable C
        (.of_forall hC)
    have hFb : IntegrableOn F (closedBall 0 (2 * R)) := by
      refine IntegrableOn.of_bound measure_closedBall_lt_top hFm.aestronglyMeasurable
        (∫ x, C * ‖f x‖) (.of_forall fun z => ?_)
      refine norm_integral_le_of_norm_le (hfi.norm.const_mul C) (.of_forall fun x => ?_)
      rw [norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    refine hFb.integrable_of_forall_notMem_eq_zero fun z hz => ?_
    rw [mem_closedBall_zero_iff, not_le] at hz
    simp [hF, hzero _ z hz]
  have hFe : ∀ t, Integrable fun z => F z * Real.exp (α * κ t z) := fun t => by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R))
      |>.exists_bound_of_continuousOn (hκc t).continuousOn
    have h : IntegrableOn (fun z => F z * Real.exp (α * κ t z)) (closedBall 0 (2 * R)) :=
      hFi.integrableOn.mul_bdd (hκc t).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_closedBall).2 (.of_forall hB))
    refine h.integrable_of_forall_notMem_eq_zero fun z hz => ?_
    rw [mem_closedBall_zero_iff, not_le] at hz
    simp [hF, hzero _ z hz]
  have hchange : ∀ t, ∫ x, ∫ y, f x * f y * Real.exp (α * kernelK k₀ t x y)
      = ∫ z, F z * Real.exp (α * κ t z) := fun t => by
    have h1 : ∀ x, ∫ y, f x * f y * Real.exp (α * kernelK k₀ t x y)
        = ∫ z, f x * f (x + z) * Real.exp (α * κ t z) := fun x => by
      rw [← integral_add_left_eq_self _ x]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [hκ]
      rw [kernelK_eq_sub_zero t x, sub_add_cancel_left]
    have h2 : Integrable (Function.uncurry fun x z : EuclideanSpace ℝ (Fin d) =>
        f x * f (x + z) * Real.exp (α * κ t z)) (volume.prod volume) := by
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R))
        |>.exists_bound_of_continuousOn (hκc t).continuousOn
      set S := closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R)
      have hS : IntegrableOn (Function.uncurry fun x z : EuclideanSpace ℝ (Fin d) =>
          f x * f (x + z) * Real.exp (α * κ t z)) S (volume.prod volume) := by
        refine IntegrableOn.of_bound (C := C * C * B) ?_ ?_ ?_
        · rw [Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
        · exact (((hfm.comp measurable_fst).mul
            (hfm.comp (measurable_fst.add measurable_snd))).mul
            ((hκc t).measurable.comp measurable_snd)).aestronglyMeasurable
        · refine (ae_restrict_iff' (measurableSet_closedBall.prod measurableSet_closedBall)).2
            (.of_forall fun p hp => ?_)
          rw [Function.uncurry_def, norm_mul]
          exact mul_le_mul (hbound _ _) (hB _ hp.2) (norm_nonneg _) (mul_nonneg hC0 hC0)
      refine hS.integrable_of_forall_notMem_eq_zero fun p hp => ?_
      rw [Function.uncurry_def]
      by_contra h
      have h' := left_ne_zero_of_mul h
      refine hp ⟨mem_closedBall_zero_iff.2 (hsupp _ (left_ne_zero_of_mul h')),
        mem_closedBall_zero_iff.2 (not_lt.1 fun hz => h' (hzero _ _ hz))⟩
    simp only [h1]
    rw [integral_integral_swap h2]
    exact integral_congr_ae (.of_forall fun z => integral_mul_const _ _)
  -- lower bound on the ball, upper bound outside
  obtain ⟨C₂, hC₂⟩ := exp_kernelK_bounds hk₀ hk₀1
  have hne : ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 → -z ≠ 0 := fun z hz => neg_ne_zero.2 hz
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨hJi, hJ⟩ := tendsto_integral_ball_max_rpow_atTop hd hα hδ
  set c := F 0 / 2 * Real.exp (-(α * C₂)) with hc
  set B := Real.exp (α * C₂) * δ ^ (-α) * ∫ z, ‖F z‖ with hB
  have hc0 : 0 < c := mul_pos (half_pos hF0) (Real.exp_pos _)
  refine tendsto_atTop_mono (fun t => ?_)
    (tendsto_atTop_add_const_right _ (-B) (hJ.const_mul_atTop hc0))
  rw [hchange, ← integral_add_compl (measurableSet_ball (x := 0) (ε := δ)) (hFe t),
    ← integral_const_mul]
  refine add_le_add ?_ (neg_le_of_abs_le ?_)
  · refine integral_mono_ae ((hJi t).const_mul c) (hFe t).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : EuclideanSpace ℝ (Fin d)))] with z hz hz0
    rw [mem_ball_zero_iff] at hz
    have h := (hC₂ α hα0 t (-z) 0 (hne z hz0)).1
    rw [sub_zero, norm_neg, min_eq_left (max_le (hz.trans hδ1).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 t.coe_nonneg)))] at h
    rw [hc, mul_assoc]
    exact mul_le_mul (hFδ z hz) h
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_max_of_le_left (norm_nonneg _)) _))
      ((half_pos hF0).le.trans (hFδ z hz))
  · rw [← Real.norm_eq_abs, hB, ← integral_const_mul]
    refine (norm_integral_le_of_norm_le (hFi.norm.const_mul _).integrableOn ?_).trans
      (setIntegral_le_integral (hFi.norm.const_mul _)
        (.of_forall fun z => mul_nonneg (by positivity) (norm_nonneg _)))
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
    have h := (hC₂ α hα0 t (-z) 0 (hne z (norm_pos_iff.1 (hδ.trans_le hz)))).2
    rw [sub_zero, norm_neg] at h
    rw [norm_mul, mul_comm, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left ?_
      (Real.exp_pos _).le)) (norm_nonneg _)
    exact Real.rpow_le_rpow_of_nonpos hδ (le_min hz hδ1.le) (neg_nonpos.2 hα0)

end MatrixChaos.Separable
