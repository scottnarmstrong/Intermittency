module

public import MatrixChaos.Common.Sobolev.Bessel.Kernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Pointwise bounds on the Bessel kernel

Local singularity and exponential decay of `G_{2s}`: `G_{2s}(z) ≤ C |z|^{2s-d}` near `0` when
`2s < d`, `≤ C_β |z|^{-β}` for every `β > 0` when `2s = d`, bounded when `2s > d`, and
`≤ C e^{-|z|/2}` at infinity. -/

public section

open MeasureTheory Real Set

namespace MatrixChaos

variable {d : ℕ}

/-- `e^{-x} ≤ β^β x^{-β}`. -/
private lemma bessel_exp_neg_le {x β : ℝ} (hx : 0 < x) (hβ : 0 ≤ β) :
    rexp (-x) ≤ β ^ β * x ^ (-β) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · simpa using hx.le
  have h : (x / β) ^ β ≤ rexp x := by
    calc (x / β) ^ β ≤ rexp (x / β) ^ β :=
          rpow_le_rpow (by positivity) (by linarith [add_one_le_exp (x / β)]) hβ.le
      _ = rexp x := by rw [← exp_mul, div_mul_cancel₀ _ hβ.ne']
  rw [div_rpow hx.le hβ.le, div_le_iff₀ (by positivity)] at h
  rw [exp_neg, rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (exp_pos x)]
  exact h

private lemma bessel_integrableOn_half {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => u ^ (t - 1) * rexp (-(u / 2))) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := t - 1) (b := 1 / 2) (by linarith)
    one_pos (by norm_num)).congr_fun
    (fun u _ => by simp only [rpow_one]; ring_nf) measurableSet_Ioi

private lemma bessel_integrableOn_inv {a : ℝ} (ha : a < 0) :
    IntegrableOn (fun v : ℝ => v ^ (a - 1) * rexp (-(1 / (8 * v)))) (Ioi 0) := by
  have hm : Measurable (fun v : ℝ => v ^ (a - 1) * rexp (-(1 / (8 * v)))) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · refine Measure.integrableOn_of_bounded (M := (1 - a) ^ (1 - a) * 8 ^ (1 - a))
      measure_Ioc_lt_top.ne hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv0 : 0 < v := hv.1
    rw [norm_of_nonneg (by positivity)]
    calc v ^ (a - 1) * rexp (-(1 / (8 * v)))
        ≤ v ^ (a - 1) * ((1 - a) ^ (1 - a) * (1 / (8 * v)) ^ (-(1 - a))) := by
          gcongr
          exact bessel_exp_neg_le (by positivity) (by linarith)
      _ = (1 - a) ^ (1 - a) * 8 ^ (1 - a) := by
          rw [one_div, inv_rpow (by positivity), rpow_neg (by positivity), inv_inv,
            mul_rpow (by norm_num) hv0.le, show v ^ (1 - a) = (v ^ (a - 1))⁻¹ by
              rw [← rpow_neg hv0.le, neg_sub]]
          field_simp
  · refine (integrableOn_Ioi_rpow_of_lt (a := a - 1) (by linarith) one_pos).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 1 < v)
    have hv0 : 0 < v := one_pos.trans hv
    rw [norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

/-- The model integral, in the non-endpoint range `β > -a`. -/
private lemma bessel_model_le_of_lt {a β : ℝ} (hβ : 0 ≤ β) (haβ : 0 < a + β) :
    ∃ K : ℝ, ∀ r : ℝ, 0 < r →
      ∫ u in Ioi 0, u ^ (a - 1) * rexp (-(u / 2)) * rexp (-(r ^ 2 / (8 * u))) ≤
        K * r ^ (-(2 * β)) := by
  refine ⟨β ^ β * 8 ^ β * ∫ u in Ioi 0, u ^ (a + β - 1) * rexp (-(u / 2)), fun r hr => ?_⟩
  rw [mul_right_comm, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((bessel_integrableOn_half haβ).const_mul _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    positivity
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have e : (r ^ 2 / (8 * u)) ^ (-β) = 8 ^ β * r ^ (-(2 * β)) * u ^ β := by
    rw [rpow_neg (by positivity), div_rpow (by positivity) (by positivity), inv_div,
      mul_rpow (by norm_num) hu.le, rpow_neg hr.le, rpow_mul hr.le, rpow_two]
    ring
  calc u ^ (a - 1) * rexp (-(u / 2)) * rexp (-(r ^ 2 / (8 * u)))
      ≤ u ^ (a - 1) * rexp (-(u / 2)) * (β ^ β * (r ^ 2 / (8 * u)) ^ (-β)) := by
        gcongr
        exact bessel_exp_neg_le (by positivity) hβ
    _ = β ^ β * 8 ^ β * r ^ (-(2 * β)) * (u ^ (a + β - 1) * rexp (-(u / 2))) := by
        rw [e, show a + β - 1 = (a - 1) + β by ring, rpow_add hu (a - 1)]
        ring

/-- The model integral at the endpoint `β = -a > 0`, by scaling `u = r² v`. -/
private lemma bessel_model_le_of_neg {a : ℝ} (ha : a < 0) :
    ∃ K : ℝ, ∀ r : ℝ, 0 < r →
      ∫ u in Ioi 0, u ^ (a - 1) * rexp (-(u / 2)) * rexp (-(r ^ 2 / (8 * u))) ≤
        K * r ^ (2 * a) := by
  refine ⟨∫ v in Ioi 0, v ^ (a - 1) * rexp (-(1 / (8 * v))), fun r hr => ?_⟩
  have hr2 : 0 < r ^ 2 := by positivity
  set g : ℝ → ℝ := fun u => u ^ (a - 1) * rexp (-(r ^ 2 / (8 * u))) with hg
  have hscale : ∀ v ∈ Ioi (0 : ℝ),
      g (r ^ 2 * v) = (r ^ 2) ^ (a - 1) * (v ^ (a - 1) * rexp (-(1 / (8 * v)))) := by
    intro v (hv : 0 < v)
    simp only [hg]
    rw [mul_rpow hr2.le hv.le, show r ^ 2 / (8 * (r ^ 2 * v)) = 1 / (8 * v) by
      field_simp, mul_assoc]
  have hgi : IntegrableOn g (Ioi 0) := by
    have h : IntegrableOn (fun v => g (r ^ 2 * v)) (Ioi 0) :=
      IntegrableOn.congr_fun ((bessel_integrableOn_inv ha).const_mul ((r ^ 2) ^ (a - 1)))
        (fun v hv => (hscale v hv).symm) measurableSet_Ioi
    rwa [integrableOn_Ioi_comp_mul_left_iff g 0 hr2, mul_zero] at h
  have hval : ∫ u in Ioi 0, g u =
      (∫ v in Ioi 0, v ^ (a - 1) * rexp (-(1 / (8 * v)))) * r ^ (2 * a) := by
    have h := integral_comp_mul_left_Ioi g 0 hr2
    rw [mul_zero, setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul,
      smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hr2.ne'] at h
    rw [← h, ← mul_assoc, show r ^ 2 * (r ^ 2) ^ (a - 1) = r ^ (2 * a) by
      rw [rpow_mul hr.le, rpow_two, mul_comm, ← rpow_add_one hr2.ne', sub_add_cancel], mul_comm]
  refine hval ▸ integral_mono_of_nonneg ?_ hgi ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    positivity
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (rpow_nonneg hu.le _)
    (exp_le_one_iff.2 (by linarith))) (exp_pos _).le

/-- Reduction of the kernel to the model integral, extracting the exponential decay. -/
private lemma bessel_le_model {s : ℝ} (hs : 0 < s) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    besselKernel d s z ≤ (Gamma s)⁻¹ * (4 * π) ^ (-((d : ℝ) / 2)) * rexp (-(1 / 2 * ‖z‖)) *
      ∫ u in Ioi 0, u ^ (s - d / 2 - 1) * rexp (-(u / 2)) * rexp (-(‖z‖ ^ 2 / (8 * u))) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hG := Gamma_pos_of_pos hs
  suffices h : (∫ u in Ioi 0, u ^ (s - 1) * rexp (-u) * besselHeat d u z) ≤
      ∫ u in Ioi 0, (4 * π) ^ (-((d : ℝ) / 2)) * (rexp (-(1 / 2 * ‖z‖)) *
        (u ^ (s - d / 2 - 1) * rexp (-(u / 2)) * rexp (-(‖z‖ ^ 2 / (8 * u))))) by
    rw [integral_const_mul, integral_const_mul] at h
    rw [besselKernel_eq hs]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hG.le)).trans_eq (by ring)
  refine integral_mono_of_nonneg ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact mul_nonneg (by positivity) (besselHeat_nonneg hu.le z)
  · refine Integrable.const_mul (Integrable.const_mul ?_ _) _
    -- integrability of the model integrand, from either of the two ranges
    have hm : Measurable (fun u : ℝ =>
        u ^ (s - d / 2 - 1) * rexp (-(u / 2)) * rexp (-(‖z‖ ^ 2 / (8 * u)))) := by fun_prop
    set a : ℝ := s - d / 2 with ha
    have hβ : 0 ≤ |a| + 1 := by positivity
    refine ((bessel_integrableOn_half (t := a + (|a| + 1))
      (by linarith [neg_abs_le a])).const_mul
        ((|a| + 1) ^ (|a| + 1) * (‖z‖ ^ 2 / 8) ^ (-(|a| + 1)))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [norm_of_nonneg (by positivity)]
    have e : (‖z‖ ^ 2 / (8 * u)) ^ (-(|a| + 1)) =
        (‖z‖ ^ 2 / 8) ^ (-(|a| + 1)) * u ^ (|a| + 1) := by
      rw [← div_div, div_rpow (by positivity) hu.le, rpow_neg hu.le, div_inv_eq_mul]
    calc u ^ (a - 1) * rexp (-(u / 2)) * rexp (-(‖z‖ ^ 2 / (8 * u)))
        ≤ u ^ (a - 1) * rexp (-(u / 2)) *
            ((|a| + 1) ^ (|a| + 1) * (‖z‖ ^ 2 / (8 * u)) ^ (-(|a| + 1))) := by
          gcongr
          exact bessel_exp_neg_le (by positivity) hβ
      _ = _ := by
          rw [e, show a + (|a| + 1) - 1 = (a - 1) + (|a| + 1) by ring, rpow_add hu (a - 1)]
          ring
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hexp : rexp (-u) * rexp (-(‖z‖ ^ 2 / (4 * u))) ≤
      rexp (-(1 / 2 * ‖z‖)) * (rexp (-(u / 2)) * rexp (-(‖z‖ ^ 2 / (8 * u)))) := by
    rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
    have h : 0 ≤ (2 * u - ‖z‖) ^ 2 / (8 * u) := by positivity
    have e : (2 * u - ‖z‖) ^ 2 / (8 * u) = u / 2 + ‖z‖ ^ 2 / (8 * u) - ‖z‖ / 2 := by
      field_simp; ring
    have e' : ‖z‖ ^ 2 / (4 * u) = 2 * (‖z‖ ^ 2 / (8 * u)) := by field_simp; ring
    linarith
  have hpow : u ^ (s - 1) * (4 * π * u) ^ (-((d : ℝ) / 2)) =
      (4 * π) ^ (-((d : ℝ) / 2)) * u ^ (s - d / 2 - 1) := by
    rw [mul_rpow (by positivity) hu.le, mul_left_comm, ← rpow_add hu]
    ring_nf
  calc u ^ (s - 1) * rexp (-u) * besselHeat d u z
      = (u ^ (s - 1) * (4 * π * u) ^ (-((d : ℝ) / 2))) *
          (rexp (-u) * rexp (-(‖z‖ ^ 2 / (4 * u)))) := by rw [besselHeat]; ring
    _ ≤ ((4 * π) ^ (-((d : ℝ) / 2)) * u ^ (s - d / 2 - 1)) *
          (rexp (-(1 / 2 * ‖z‖)) * (rexp (-(u / 2)) * rexp (-(‖z‖ ^ 2 / (8 * u))))) := by
        rw [hpow]; gcongr
    _ = _ := by ring

/-- Passing from a bound `K |z|^{-β}` on the model integral to the final shape. -/
private lemma bessel_le_of_model {s β K : ℝ} (hs : 0 < s) (hβ : 0 ≤ β)
    (hK : ∀ r : ℝ, 0 < r →
      ∫ u in Ioi 0, u ^ (s - d / 2 - 1) * rexp (-(u / 2)) * rexp (-(r ^ 2 / (8 * u))) ≤
        K * r ^ (-β)) :
    ∃ C c : ℝ, 0 < c ∧ ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 →
      besselKernel d s z ≤ C * (min ‖z‖ 1) ^ (-β) * rexp (-(c * ‖z‖)) := by
  have hG := Gamma_pos_of_pos hs
  have hK0 : 0 ≤ K := by
    have h := (setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) => (by positivity :
      0 ≤ u ^ (s - d / 2 - 1) * rexp (-(u / 2)) * rexp (-((1 : ℝ) ^ 2 / (8 * u))))).trans
        (hK 1 one_pos)
    simpa using h
  refine ⟨(Gamma s)⁻¹ * (4 * π) ^ (-((d : ℝ) / 2)) * K, 1 / 2, by norm_num, fun z hz => ?_⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hmin : ‖z‖ ^ (-β) ≤ (min ‖z‖ 1) ^ (-β) :=
    rpow_le_rpow_of_nonpos (lt_min hr one_pos) (min_le_left _ _) (neg_nonpos.2 hβ)
  refine (bessel_le_model hs hz).trans ?_
  refine (mul_le_mul_of_nonneg_left ((hK _ hr).trans (mul_le_mul_of_nonneg_left hmin hK0))
    (by positivity)).trans_eq ?_
  ring

/-- Away from the endpoint: for every `β ≥ 0` with `β > d - 2s`,
`G_{2s}(z) ≤ C (|z| ∧ 1)^{-β} e^{-c|z|}`. This gives boundedness for `2s > d` (`β = 0`) and an
arbitrarily weak singularity at `2s = d`. -/
theorem besselKernel_le_of_lt {s β : ℝ} (hs : 0 < s) (hβ : 0 ≤ β) (hsβ : d - 2 * s < β) :
    ∃ C c : ℝ, 0 < c ∧ ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 →
      besselKernel d s z ≤ C * (min ‖z‖ 1) ^ (-β) * rexp (-(c * ‖z‖)) := by
  obtain ⟨K, hK⟩ := bessel_model_le_of_lt (a := s - d / 2) (β := β / 2) (by linarith)
    (by linarith)
  refine bessel_le_of_model (K := K) hs hβ fun r hr => ?_
  simpa only [mul_div_cancel₀ β two_ne_zero] using hK r hr

/-- Local singularity and exponential decay of the Bessel kernel, in one bound: the exponent of
`|z| ∧ 1` is `2s - d` for `2s < d`, `-1` for `2s = d` and `0` for `2s > d`. -/
theorem besselKernel_le {s : ℝ} (hs : 0 < s) :
    ∃ C c : ℝ, 0 < c ∧ ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 →
      besselKernel d s z ≤ C * (min ‖z‖ 1) ^ (min (2 * s - d) 0 - (if 2 * s = d then 1 else 0)) *
        rexp (-(c * ‖z‖)) := by
  rcases lt_trichotomy (2 * s) d with h | h | h
  · rw [min_eq_left (by linarith), ite_eq_right h.ne, sub_zero]
    obtain ⟨K, hK⟩ := bessel_model_le_of_neg (a := s - d / 2) (by linarith)
    have := bessel_le_of_model (d := d) (β := d - 2 * s) (K := K) hs (by linarith) fun r hr => by
      rw [show -((d : ℝ) - 2 * s) = 2 * (s - d / 2) by ring]
      exact hK r hr
    simpa only [neg_sub] using this
  · rw [show min (2 * s - (d : ℝ)) 0 - (if 2 * s = d then 1 else 0) = -1 by
      rw [ite_eq_left h, h, sub_self, min_self, zero_sub]]
    exact besselKernel_le_of_lt hs zero_le_one (by linarith)
  · rw [show min (2 * s - (d : ℝ)) 0 - (if 2 * s = d then 1 else 0) = -0 by
      rw [ite_eq_right h.ne', min_eq_right (by linarith), sub_zero, neg_zero]]
    exact besselKernel_le_of_lt hs le_rfl (by linarith)

end MatrixChaos
