module

public import MatrixChaos.Frozen.Defs.kernelK
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MatrixChaos.Triadic.Mart.Pair
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The logarithmic estimates for the kernel `K_t`

Elementary identities for `K_t(x, y) = ∫_0^t k₀(e^s (x - y)) ds`, and, under (K1) with `κ₀ = 1`,
the estimate `|K_t(x, y) - t ∧ log₊(1/|x - y|)| ≤ C₂` with its exponential form
(`e.pf.sep.kernel`, `sections/08-pf-separable.tex:22-26`) and the convergence of `K_t(x, y)` as
`t → ∞` for `x ≠ y` (`sections/08-pf-separable.tex:33`). -/

public section

open MeasureTheory Filter Topology Set
open scoped NNReal Real

namespace MatrixChaos.Separable

variable {d : ℕ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-! ## Identities -/

/-- `K_t(x, y)` depends only on `x - y`. -/
theorem kernelK_eq_sub_zero (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) :
    kernelK k₀ t x y = kernelK k₀ t (x - y) 0 := by
  simp [kernelK]

/-- `|K_t(x, y)| ≤ k₀(0) t` if `k₀` is positive definite. -/
theorem abs_kernelK_le (hk : IsPosDefKernel k₀) (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) :
    |kernelK k₀ t x y| ≤ k₀ 0 * t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
    (C := k₀ 0) (f := fun s => k₀ (Real.exp s • (x - y)))
    fun s _ => Triadic.abs_kernel_le_at_zero hk _
  simpa [kernelK] using h

/-- `K_t(x, y)` is jointly continuous in `(t, x, y)`. -/
theorem continuous_kernelK (hk : Continuous k₀) :
    Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      kernelK k₀ p.1 p.2.1 p.2.2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (s : ℝ) =>
      k₀ (Real.exp s • (p.2.1 - p.2.2))) (by fun_prop) (by fun_prop)

/-- The scaling cocycle `K_{s+u}(x, y) = K_s(x, y) + K_u(e^s x, e^s y)`
(`sections/10-pf-noise.tex:5`). -/
theorem kernelK_add (hk : Continuous k₀) (s u : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) :
    kernelK k₀ (s + u) x y
      = kernelK k₀ s x y + kernelK k₀ u (Real.exp s • x) (Real.exp s • y) := by
  have hf : ∀ a b : ℝ, IntervalIntegrable (fun r => k₀ (Real.exp r • (x - y))) volume a b :=
    fun a b => (hk.comp (by fun_prop)).intervalIntegrable _ _
  simp only [kernelK, NNReal.coe_add]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 s) (hf s (s + u))]
  have h := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := u)
    (fun r => k₀ (Real.exp r • (x - y))) s
  rw [add_zero] at h
  rw [← h]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [← smul_sub, smul_smul, ← Real.exp_add, add_comm (s : ℝ)]

/-! ## The estimates under (K1) -/

private theorem integral_exp_mul_sub {c : ℝ} (hc : c ≠ 0) (s a b : ℝ) :
    ∫ u in a..b, Real.exp (c * (u - s))
      = (Real.exp (c * (b - s)) - Real.exp (c * (a - s))) / c := by
  have hd : ∀ u : ℝ, HasDerivAt (fun v => Real.exp (c * (v - s)) / c)
      (Real.exp (c * (u - s))) u := fun u => by
    have := ((((hasDerivAt_id u).sub_const s).const_mul c).exp).div_const c
    simpa [hc] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (Continuous.intervalIntegrable (by fun_prop) _ _), sub_div]

private theorem posLog_one_div {r : ℝ} (hr : 0 < r) : log⁺ (1 / r) = -Real.log (min r 1) := by
  rcases le_total r 1 with h | h
  · rw [min_eq_left h, Real.posLog_eq_log, one_div, Real.log_inv]
    rw [abs_of_pos (by positivity)]
    exact (one_le_div hr).2 h
  · rw [min_eq_right h, Real.log_one, neg_zero, Real.posLog_eq_zero_iff,
      abs_of_pos (by positivity)]
    exact (div_le_one hr).2 h

/-- (`e.pf.sep.kernel`, `sections/08-pf-separable.tex:22`) Under (K1) with `κ₀ = 1`:
`|K_t(x, y) - t ∧ s_*| ≤ C₂` for `x ≠ y`, where `s_* = log₊(1/|x - y|)`. -/
theorem abs_kernelK_sub_le (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) :
    ∃ C₂, ∀ (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)), x ≠ y →
      |kernelK k₀ t x y - min (t : ℝ) (log⁺ (1 / ‖x - y‖))| ≤ C₂ := by
  obtain ⟨hc, -, -, -, η, α, C₀, C₁, hη, hα, hC₀, hC₁, hnear, hfar⟩ := hk₀
  refine ⟨C₀ / η + C₁ / α, fun t x y hxy => ?_⟩
  set z := x - y with hz_def
  have hz : 0 < ‖z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set s := log⁺ (1 / ‖z‖) with hs
  set m := min (t : ℝ) s with hm
  have hs0 : 0 ≤ s := Real.posLog_nonneg
  have hm0 : 0 ≤ m := le_min t.coe_nonneg hs0
  have hmt : m ≤ t := min_le_left _ _
  have hms : m ≤ s := min_le_right _ _
  have hf : ∀ a b : ℝ, IntervalIntegrable (fun u => k₀ (Real.exp u • z)) volume a b :=
    fun a b => (hc.comp (by fun_prop)).intervalIntegrable _ _
  have hnorm : ∀ u, ‖Real.exp u • z‖ = Real.exp u * ‖z‖ := fun u => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le]
  -- `e^s |z| = max |z| 1`
  have hes : Real.exp s * ‖z‖ = max ‖z‖ 1 := by
    rw [hs, posLog_one_div hz, Real.exp_neg, Real.exp_log (lt_min hz one_pos)]
    rcases le_total ‖z‖ 1 with h | h
    · rw [min_eq_left h, max_eq_right h, inv_mul_cancel₀ hz.ne']
    · rw [min_eq_right h, max_eq_left h, inv_one, one_mul]
  have hsplit : kernelK k₀ t x y - m
      = (∫ u in 0..m, (k₀ (Real.exp u • z) - 1)) + ∫ u in m..t, k₀ (Real.exp u • z) := by
    rw [intervalIntegral.integral_sub (hf _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [kernelK, ← hz_def, sub_zero, smul_eq_mul, mul_one]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 m) (hf m t)]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rcases hm0.eq_or_lt with h0 | h0
    · rw [← h0, intervalIntegral.integral_same, abs_zero]
      positivity
    have hz1 : ‖z‖ ≤ 1 := by
      by_contra h
      have : s = 0 := by
        rw [hs, posLog_one_div hz, min_eq_right (not_le.1 h).le, Real.log_one, neg_zero]
      linarith
    rw [max_eq_right hz1] at hes
    have hg : Continuous fun u => C₀ * Real.exp (η * (u - s)) := by fun_prop
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hm0
      (.of_forall fun u hu => ?_) (hg.intervalIntegrable _ _)).trans ?_
    · have hu' : Real.exp u * ‖z‖ = Real.exp (u - s) := by
        rw [Real.exp_sub, eq_div_iff (Real.exp_pos s).ne', mul_assoc, mul_comm ‖z‖, hes,
          mul_one]
      have h1 : ‖Real.exp u • z‖ ≤ 1 := by
        rw [hnorm, hu', Real.exp_le_one_iff]
        linarith [hu.2]
      have := hnear _ h1
      rwa [hk₀1, abs_sub_comm, hnorm, hu', ← Real.exp_mul, mul_comm (u - s)] at this
    · rw [intervalIntegral.integral_const_mul, integral_exp_mul_sub hη.ne', div_eq_mul_inv C₀,
        div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (inv_nonneg.2 hη.le) ?_) hC₀.le
      have : Real.exp (η * (m - s)) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hη.le (by linarith))
      linarith [Real.exp_pos (η * (0 - s))]
  · rcases le_or_gt (t : ℝ) s with hts | hst
    · rw [hm, min_eq_left hts, intervalIntegral.integral_same, abs_zero]
      positivity
    have hms' : m = s := min_eq_right hst.le
    rw [hms']
    have hg : Continuous fun u => C₁ * Real.exp (-α * (u - s)) := by fun_prop
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hst.le
      (.of_forall fun u _ => ?_) (hg.intervalIntegrable _ _)).trans ?_
    · have hle : Real.exp (u - s) ≤ 1 + ‖Real.exp u • z‖ := by
        have h1 : 1 ≤ Real.exp s * ‖z‖ := hes ▸ le_max_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (u - s)).le
        rw [mul_one, ← mul_assoc, ← Real.exp_add, sub_add_cancel] at h2
        rw [hnorm]
        linarith
      refine (hfar _).trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
      refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hle (neg_nonpos.2 hα.le)).trans_eq ?_
      rw [← Real.exp_mul, mul_comm]
    · rw [intervalIntegral.integral_const_mul, integral_exp_mul_sub (neg_ne_zero.2 hα.ne'),
        sub_self, mul_zero, Real.exp_zero, div_neg, ← neg_div, neg_sub, div_eq_mul_inv C₁,
        div_eq_mul_inv (1 - _)]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (inv_nonneg.2 hα.le) ?_) hC₁.le
      linarith [Real.exp_pos (-α * (t - s))]

/-- Both sides of `e.pf.sep.kernel` (`sections/08-pf-separable.tex:23-26`): the constant `C₂`
depends only on `k₀`, and the exponent `α ≥ 0` is arbitrary. -/
theorem exp_kernelK_bounds (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) :
    ∃ C₂, ∀ α : ℝ, 0 ≤ α → ∀ (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)), x ≠ y →
      Real.exp (-(α * C₂)) * (min (max ‖x - y‖ (Real.exp (-t))) 1) ^ (-α)
          ≤ Real.exp (α * kernelK k₀ t x y) ∧
        Real.exp (α * kernelK k₀ t x y) ≤ Real.exp (α * C₂) * (min ‖x - y‖ 1) ^ (-α) := by
  obtain ⟨C, hC⟩ := abs_kernelK_sub_le hk₀ hk₀1
  refine ⟨C, fun α hα t x y hxy => ?_⟩
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have h := abs_le.1 (hC t x y hxy)
  rw [posLog_one_div hr] at h
  have hmin : 0 < min ‖x - y‖ 1 := lt_min hr one_pos
  have hq : min (max ‖x - y‖ (Real.exp (-t))) 1 = max (min ‖x - y‖ 1) (Real.exp (-t)) := by
    rw [min_max_distrib_right, min_eq_left (a := Real.exp (-(t : ℝ)))]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 t.coe_nonneg)
  have hlog : Real.log (min (max ‖x - y‖ (Real.exp (-t))) 1)
      = -min (t : ℝ) (-Real.log (min ‖x - y‖ 1)) := by
    rw [hq, Real.strictMonoOn_log.monotoneOn.map_max hmin (Real.exp_pos _), Real.log_exp,
      ← max_neg_neg, neg_neg, max_comm]
  constructor
  · rw [Real.rpow_def_of_pos (hq ▸ lt_max_of_lt_left hmin), hlog, ← Real.exp_add,
      Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left h.1 hα]
  · rw [Real.rpow_def_of_pos hmin, ← Real.exp_add, Real.exp_le_exp]
    have h2 : kernelK k₀ t x y ≤ C - Real.log (min ‖x - y‖ 1) := by
      linarith [h.2, min_le_right (t : ℝ) (-Real.log (min ‖x - y‖ 1))]
    nlinarith [mul_le_mul_of_nonneg_left h2 hα]

/-- For `x ≠ y`, `K_t(x, y)` converges to `∫_0^∞ k₀(e^s (x - y)) ds` as `t → ∞`
(`sections/08-pf-separable.tex:33`). -/
theorem tendsto_kernelK_atTop (hk₀ : SatisfiesK1 k₀) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : x ≠ y) :
    Tendsto (fun t : ℝ≥0 => kernelK k₀ t x y) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), k₀ (Real.exp s • (x - y)))) := by
  obtain ⟨hc, -, -, -, -, α, -, C₁, -, hα, -, hC₁, -, hfar⟩ := hk₀
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hint : IntegrableOn (fun s => k₀ (Real.exp s • (x - y))) (Ioi (0 : ℝ)) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hα).const_mul (C₁ * ‖x - y‖ ^ (-α)))
      (hc.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun s => ?_)
    refine (hfar _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    have hnorm : ‖Real.exp s • (x - y)‖ = ‖x - y‖ * Real.exp s := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le, mul_comm]
    refine (Real.rpow_le_rpow_of_nonpos (mul_pos hr (Real.exp_pos s))
      (by rw [hnorm]; linarith) (neg_nonpos.2 hα.le)).trans_eq ?_
    rw [Real.mul_rpow hr.le (Real.exp_pos s).le, ← Real.exp_mul, mul_neg, mul_comm s, neg_mul]
  exact intervalIntegral_tendsto_integral_Ioi 0 hint (NNReal.tendsto_coe_atTop.2 tendsto_id)

end MatrixChaos.Separable
