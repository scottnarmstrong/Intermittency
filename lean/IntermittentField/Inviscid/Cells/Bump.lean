module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-dimensional smooth cut-offs for the face identity

`ivcells_step δ` is a smooth nondecreasing step from `0` (on `s ≤ -δ`) to `1` (on `s ≥ δ`), `ivcells_bump δ` is its
derivative: a nonnegative bump of mass one supported in `[-δ, δ]`, and `ivcells_theta a b δ` is a smooth cut-off of the
interval `(a, b)`, with derivative `ivcells_bump δ (· - a) - ivcells_bump δ (· - b)`. The bump is an approximate identity:
`∫ F(t) ivcells_bump δ (t - c) dt → F(c)` as `δ ↓ 0` for continuous `F`.
-/

public section

open MeasureTheory Filter Topology Set

namespace IntermittentField

/-- A smooth step from `0` on `s ≤ -δ` to `1` on `s ≥ δ`. -/
@[expose] noncomputable def ivcells_step (δ s : ℝ) : ℝ := Real.smoothTransition ((s + δ) / (2 * δ))

/-- Its derivative: a smooth nonnegative bump of mass one supported in `[-δ, δ]`. -/
@[expose] noncomputable def ivcells_bump (δ s : ℝ) : ℝ := deriv Real.smoothTransition ((s + δ) / (2 * δ)) / (2 * δ)

/-- The smooth cut-off of `(a, b)`: `0` outside `(a - δ, b + δ)`, `1` on `[a + δ, b - δ]`. -/
@[expose] noncomputable def ivcells_theta (a b δ s : ℝ) : ℝ := ivcells_step δ (s - a) - ivcells_step δ (s - b)

theorem ivcells_step_hasDerivAt {δ : ℝ} (s : ℝ) :
    HasDerivAt (ivcells_step δ) (ivcells_bump δ s) s := by
  have h := (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    ((s + δ) / (2 * δ))
  have h2 : HasDerivAt (fun s : ℝ ↦ (s + δ) / (2 * δ)) (1 / (2 * δ)) s :=
    ((hasDerivAt_id s).add_const δ).div_const _
  have := h.hasDerivAt.comp s h2
  unfold ivcells_step ivcells_bump
  rw [div_eq_mul_one_div]
  exact this

theorem ivcells_contDiff_step {δ : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (ivcells_step δ) := by
  unfold ivcells_step
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem ivcells_contDiff_theta (a b δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ivcells_theta a b δ) := by
  unfold ivcells_theta
  exact (ivcells_contDiff_step.comp (contDiff_id.sub contDiff_const)).sub
    (ivcells_contDiff_step.comp (contDiff_id.sub contDiff_const))

theorem ivcells_step_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (ivcells_step δ) := fun s t hst ↦
  Real.smoothTransition.monotone (by gcongr)

theorem ivcells_step_nonneg (δ s : ℝ) : 0 ≤ ivcells_step δ s := Real.smoothTransition.nonneg _

theorem ivcells_step_le_one (δ s : ℝ) : ivcells_step δ s ≤ 1 := Real.smoothTransition.le_one _

theorem ivcells_step_of_le {δ s : ℝ} (hδ : 0 < δ) (h : s ≤ -δ) : ivcells_step δ s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [div_nonpos_iff]
  right
  constructor <;> linarith

theorem ivcells_step_of_ge {δ s : ℝ} (hδ : 0 < δ) (h : δ ≤ s) : ivcells_step δ s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem ivcells_bump_nonneg {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : 0 ≤ ivcells_bump δ s :=
  (ivcells_step_hasDerivAt s).nonneg_of_monotone (ivcells_step_mono hδ)

theorem ivcells_bump_eq_zero {δ s : ℝ} (hδ : 0 < δ) (h : δ < |s|) : ivcells_bump δ s = 0 := by
  rcases lt_abs.1 h with h | h
  · have hev : ivcells_step δ =ᶠ[𝓝 s] fun _ ↦ 1 :=
      (eventually_gt_nhds h).mono fun t ht ↦ ivcells_step_of_ge hδ ht.le
    exact (ivcells_step_hasDerivAt s).unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)
  · have hev : ivcells_step δ =ᶠ[𝓝 s] fun _ ↦ 0 :=
      (eventually_lt_nhds (by linarith : s < -δ)).mono fun t ht ↦ ivcells_step_of_le hδ ht.le
    exact (ivcells_step_hasDerivAt s).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)

theorem ivcells_continuous_bump {δ : ℝ} : Continuous (ivcells_bump δ) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) := by
    have := (Real.smoothTransition.contDiff (n := ⊤))
    exact (contDiff_infty_iff_deriv.1 this).2
  unfold ivcells_bump
  exact (h.continuous.comp (by fun_prop)).div_const _

theorem ivcells_integral_bump {δ : ℝ} (hδ : 0 < δ) (c : ℝ) : ∫ t, ivcells_bump δ (t - c) = 1 := by
  have hz : ∀ t ∉ Icc (c - δ) (c + δ), ivcells_bump δ (t - c) = 0 := fun t ht ↦ by
    refine ivcells_bump_eq_zero hδ ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c - δ) (b := c + δ)
    (f := fun t ↦ ivcells_step δ (t - c)) (f' := fun t ↦ ivcells_bump δ (t - c))
    (fun t _ ↦ (ivcells_step_hasDerivAt (t - c)).comp_sub_const t c)
    (((ivcells_continuous_bump).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
  rw [this, ivcells_step_of_ge hδ (by linarith), ivcells_step_of_le hδ (by linarith)]
  norm_num

theorem ivcells_theta_hasDerivAt {δ : ℝ} (a b s : ℝ) :
    HasDerivAt (ivcells_theta a b δ) (ivcells_bump δ (s - a) - ivcells_bump δ (s - b)) s :=
  ((ivcells_step_hasDerivAt (s - a)).comp_sub_const s a).sub
    ((ivcells_step_hasDerivAt (s - b)).comp_sub_const s b)

theorem ivcells_theta_nonneg {a b : ℝ} (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    0 ≤ ivcells_theta a b δ s :=
  sub_nonneg.2 (ivcells_step_mono hδ (by linarith))

theorem ivcells_theta_le_one (a b δ s : ℝ) : ivcells_theta a b δ s ≤ 1 :=
  (sub_le_self _ (ivcells_step_nonneg _ _)).trans (ivcells_step_le_one _ _)

theorem ivcells_theta_of_mem {a b δ s : ℝ} (hδ : 0 < δ) (h1 : a + δ ≤ s) (h2 : s ≤ b - δ) :
    ivcells_theta a b δ s = 1 := by
  rw [ivcells_theta, ivcells_step_of_ge hδ (by linarith), ivcells_step_of_le hδ (by linarith)]
  norm_num

theorem ivcells_theta_of_lt {a b δ s : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (h : s ≤ a - δ) :
    ivcells_theta a b δ s = 0 := by
  rw [ivcells_theta, ivcells_step_of_le hδ (by linarith), ivcells_step_of_le hδ (by linarith)]
  norm_num

theorem ivcells_theta_of_gt {a b δ s : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (h : b + δ ≤ s) :
    ivcells_theta a b δ s = 0 := by
  rw [ivcells_theta, ivcells_step_of_ge hδ (by linarith), ivcells_step_of_ge hδ (by linarith)]
  norm_num

theorem ivcells_hasCompactSupport_bump {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    HasCompactSupport fun t ↦ ivcells_bump δ (t - c) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := c - δ) (b := c + δ)) fun t ht ↦ ?_
  refine ivcells_bump_eq_zero hδ ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht | ht
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

theorem ivcells_integrable_bump {δ : ℝ} (hδ : 0 < δ) (c : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    Integrable fun t ↦ F t * ivcells_bump δ (t - c) :=
  (hF.mul (ivcells_continuous_bump.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
    ((ivcells_hasCompactSupport_bump hδ c).mul_left)

/-- The bump is an approximate identity. -/
theorem ivcells_tendsto_bump {F : ℝ → ℝ} (hF : Continuous F) (c : ℝ) :
    Tendsto (fun δ ↦ ∫ t, F t * ivcells_bump δ (t - c)) (𝓝[>] 0) (𝓝 (F c)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hFη⟩ := Metric.continuousAt_iff.1 (hF.continuousAt (x := c)) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ
  have hδ0 : 0 < δ := hδ.1
  have h1 : (∫ t, F t * ivcells_bump δ (t - c)) - F c =
      ∫ t, (F t - F c) * ivcells_bump δ (t - c) := by
    have hint := ivcells_integrable_bump hδ0 c (continuous_const (y := F c))
    have := ivcells_integral_bump hδ0 c
    simp only [sub_mul]
    rw [integral_sub (ivcells_integrable_bump hδ0 c hF) hint, integral_const_mul, this, mul_one]
  rw [Real.dist_eq, h1]
  have hbd : ‖∫ t, (F t - F c) * ivcells_bump δ (t - c)‖ ≤ ∫ t, ε / 2 * ivcells_bump δ (t - c) := by
    refine norm_integral_le_of_norm_le ((ivcells_integrable_bump hδ0 c (continuous_const (y := ε / 2))).congr
      (Eventually.of_forall fun t ↦ by simp only [mul_comm])) (Eventually.of_forall fun t ↦ ?_)
    rcases le_or_gt (|t - c|) δ with h | h
    · have := hFη (show dist t c < η by rw [Real.dist_eq]; linarith [hδ.2])
      rw [Real.dist_eq] at this
      rw [norm_mul, Real.norm_of_nonneg (ivcells_bump_nonneg hδ0 _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right this.le (ivcells_bump_nonneg hδ0 _)
    · simp [ivcells_bump_eq_zero hδ0 h]
  rw [integral_const_mul, ivcells_integral_bump hδ0 c, mul_one] at hbd
  exact lt_of_le_of_lt hbd (half_lt_self hε)

end IntermittentField
