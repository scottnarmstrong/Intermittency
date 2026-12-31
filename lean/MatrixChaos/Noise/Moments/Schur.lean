module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.kernelK
import MatrixChaos.Noise.Kernel.Profile
import MatrixChaos.Separable.KernelEst.K2
import MatrixChaos.Separable.KernelEst.Log

/-! # The spatial Schur bound for a noise increment

A covariance kernel of range `exp (-u)` has Schur bound proportional to
`exp (-d * u)`. The estimate uses the volume of one ball and applies to
arbitrary square-integrable spatial weights.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MatrixChaos.Noise

private theorem lintegral_schur {S : Type*} [MeasurableSpace S] {μ : Measure S} [SFinite μ]
    {K : S × S → ℝ≥0∞} (hK : Measurable K) {a : S → ℝ≥0} (ha : Measurable a)
    {M : ℝ≥0∞} (hr : ∀ x, (∫⁻ y, K (x, y) ∂μ) ≤ M)
    (hc : ∀ y, (∫⁻ x, K (x, y) ∂μ) ≤ M) :
    (∫⁻ z, K z * ((a z.1 : ℝ≥0∞) * a z.2) ∂μ.prod μ) ≤
      M * ∫⁻ x, (a x : ℝ≥0∞) ^ 2 ∂μ := by
  let f (x : S) := (a x : ℝ≥0∞) ^ 2
  have hf : Measurable f := (measurable_coe_nnreal_ennreal.comp ha).pow_const _
  have hx : (∫⁻ z, K z * f z.1 ∂μ.prod μ) ≤ M * ∫⁻ x, f x ∂μ := by
    rw [lintegral_prod (fun z => K z * f z.1) (hK.mul (hf.comp measurable_fst)).aemeasurable, mul_comm,
      ← lintegral_mul_const _ hf]
    refine lintegral_mono fun x => ?_
    change (∫⁻ y, K (x, y) * f x ∂μ) ≤ _
    rw [lintegral_mul_const _ (show Measurable (fun y => K (x, y)) from
      hK.comp measurable_prodMk_left)]
    exact (mul_le_mul_of_nonneg_right (hr x) bot_le).trans_eq (mul_comm M (f x))
  have hy : (∫⁻ z, K z * f z.2 ∂μ.prod μ) ≤ M * ∫⁻ y, f y ∂μ := by
    rw [lintegral_prod_symm' (fun z => K z * f z.2) (hK.mul (hf.comp measurable_snd)), mul_comm,
      ← lintegral_mul_const _ hf]
    refine lintegral_mono fun y => ?_
    change (∫⁻ x, K (x, y) * f y ∂μ) ≤ _
    rw [lintegral_mul_const _ (show Measurable (fun x => K (x, y)) from
      hK.comp measurable_prodMk_right)]
    exact (mul_le_mul_of_nonneg_right (hc y) bot_le).trans_eq (mul_comm M (f y))
  let g (z : S × S) := K z * ((a z.1 : ℝ≥0∞) * a z.2)
  have hg : Measurable g := hK.mul
    (((measurable_coe_nnreal_ennreal.comp ha).comp measurable_fst).mul
      ((measurable_coe_nnreal_ennreal.comp ha).comp measurable_snd))
  change (∫⁻ z, g z ∂μ.prod μ) ≤ M * ∫⁻ x, f x ∂μ
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).mp
  rw [← lintegral_const_mul _ hg, two_mul (M * _)]
  calc
    _ ≤ ∫⁻ z, K z * f z.1 + K z * f z.2 ∂μ.prod μ := by
      refine lintegral_mono fun z => ?_
      dsimp only [g, f]
      rw [← mul_assoc, mul_comm 2 (K z), mul_assoc, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have h := two_mul_le_add_sq (a z.1 : ℝ) (a z.2 : ℝ)
      have h' : (2 : ℝ≥0) * (a z.1 * a z.2) ≤ a z.1 ^ 2 + a z.2 ^ 2 := by
        exact_mod_cast (show 2 * ((a z.1 : ℝ) * a z.2) ≤
          (a z.1 : ℝ) ^ 2 + (a z.2 : ℝ) ^ 2 by simpa only [mul_assoc] using h)
      exact_mod_cast h'
    _ ≤ _ := by
      rw [lintegral_add_left (show Measurable (fun z => K z * f z.1) from
        hK.mul (hf.comp measurable_fst))]
      exact add_le_add hx hy

/-- A nonnegative kernel bounded by `c` and supported at distances below
`exp (-u)` has spatial Schur bound `c * |B(0,1)| * exp (-d*u)`. -/
theorem lintegral_noiseCov_mul_le {d : ℕ} (hd : 1 ≤ d) (u : ℝ)
    {K : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hK : Measurable K) {c : ℝ≥0∞} (hb : ∀ z, K z ≤ c)
    (hs : ∀ z, Real.exp (-u) ≤ dist z.1 z.2 → K z = 0)
    {a : EuclideanSpace ℝ (Fin d) → ℝ≥0} (ha : Measurable a) :
    (∫⁻ z, K z * ((a z.1 : ℝ≥0∞) * a z.2) ∂volume.prod volume) ≤
      (c * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ENNReal.ofReal (Real.exp (-(d : ℝ) * u))) * ∫⁻ x, (a x : ℝ≥0∞) ^ 2 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hvol (x : EuclideanSpace ℝ (Fin d)) :
      c * volume (Metric.ball x (Real.exp (-u))) =
        c * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ENNReal.ofReal (Real.exp (-(d : ℝ) * u)) := by
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
      ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
    rw [show (d : ℝ) * -u = -(d : ℝ) * u by ring]
    ac_rfl
  refine lintegral_schur hK ha (fun x => ?_) (fun y => ?_)
  · rw [← hvol x, ← lintegral_indicator_const Metric.isOpen_ball.measurableSet]
    refine lintegral_mono fun y => ?_
    by_cases h : y ∈ Metric.ball x (Real.exp (-u))
    · simpa only [indicator_of_mem h] using hb (x, y)
    · rw [hs (x, y) (by simpa only [Metric.mem_ball, not_lt, dist_comm] using h),
        indicator_of_notMem h]
  · rw [← hvol y, ← lintegral_indicator_const Metric.isOpen_ball.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases h : x ∈ Metric.ball y (Real.exp (-u))
    · simpa only [indicator_of_mem h] using hb (x, y)
    · rw [hs (x, y) (by simpa only [Metric.mem_ball, not_lt] using h),
        indicator_of_notMem h]

/-- Schur's estimate for the spatial covariance of a noise increment on `[s,t]`. -/
theorem lintegral_kernelK_increment_mul_le {d : ℕ} (hd : 1 ≤ d)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ)
    {s t : ℝ≥0} (hst : s ≤ t) {a : EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (ha : Measurable a) :
    (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (kernelK k₀ t z.1 z.2 - kernelK k₀ s z.1 z.2) *
        ((a z.1 : ℝ≥0∞) * a z.2) ∂volume.prod volume) ≤
      (ENNReal.ofReal ((t : ℝ) - s) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ENNReal.ofReal (Real.exp (-(d : ℝ) * s))) * ∫⁻ x, (a x : ℝ≥0∞) ^ 2 := by
  have hc := continuous_kernelK_zero hk
  have hm (r : ℝ≥0) : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      kernelK k₀ r z.1 z.2 := by
    have H : Continuous fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        kernelK k₀ r (z.1 - z.2) 0 :=
      hc.comp (continuous_const.prodMk (continuous_fst.sub continuous_snd))
    convert H.measurable using 1
    exact funext fun z => Separable.kernelK_eq_sub_zero r z.1 z.2
  refine lintegral_noiseCov_mul_le hd s (((hm t).sub (hm s)).ennreal_ofReal)
    (fun z => ENNReal.ofReal_le_ofReal ?_) (fun z hz => ?_) ha
  · have hcont : Continuous fun u : ℝ => k₀ (Real.exp u • (z.1 - z.2)) :=
      (Separable.contDiff_of_satisfiesK2 hk).continuous.comp (by fun_prop)
    simp only [Pi.sub_apply, kernelK]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s t), add_sub_cancel_left]
    exact (intervalIntegral.integral_mono_on (NNReal.coe_le_coe.2 hst)
      (hcont.intervalIntegrable s t) (intervalIntegrable_const (c := (1 : ℝ)))
      fun u _ => k2_le_one hk _).trans_eq (by simp)
  · rw [dist_eq_norm] at hz
    simp only [Pi.sub_apply]
    rw [Separable.kernelK_eq_of_satisfiesK2 hk hst hz, sub_self, ENNReal.ofReal_zero]

end MatrixChaos.Noise
