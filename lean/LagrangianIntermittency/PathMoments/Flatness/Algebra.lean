module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.Order.Field

/-! # The real-variable steps of the flatness along the path

The elementary inequalities and limits, `sections/09-path.tex:174-178` (proof of Corollary 3.8):
taking logarithms of two-sided bounds, the additive error of `e.E.flatness`, the interpolation
exponent of `e.E.near2` and the limits of the ratios. -/

public section

open Filter Topology AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency.PathMoments

/-- Logarithms of a two-sided bound in `ℝ≥0∞` with positive finite sides. -/
theorem ljflat_log_bounds {X : ℝ≥0∞} {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : ENNReal.ofReal (a * Real.exp u) ≤ X) (hhi : X ≤ ENNReal.ofReal (b * Real.exp v)) :
    X ≠ ⊤ ∧ 0 < X.toReal ∧ Real.log a + u ≤ Real.log X.toReal ∧
      Real.log X.toReal ≤ Real.log b + v := by
  have htop : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  have hlo' : a * Real.exp u ≤ X.toReal := (ENNReal.ofReal_le_iff_le_toReal htop).1 hlo
  have hhi' : X.toReal ≤ b * Real.exp v :=
    ENNReal.toReal_le_of_le_ofReal (mul_pos hb (Real.exp_pos _)).le hhi
  have hpos : 0 < X.toReal := (mul_pos ha (Real.exp_pos _)).trans_le hlo'
  refine ⟨htop, hpos, ?_, ?_⟩
  · have h := Real.log_le_log (mul_pos ha (Real.exp_pos _)) hlo'
    rwa [Real.log_mul ha.ne' (Real.exp_ne_zero _), Real.log_exp] at h
  · have h := Real.log_le_log hpos hhi'
    rwa [Real.log_mul hb.ne' (Real.exp_ne_zero _), Real.log_exp] at h

/-- The additive error of `e.E.flatness`: `x` is the error of `log (3^{−np} S^L_p)` and `y` that of
`log (3^{−2n} S^L_2)`. -/
theorem ljflat_error_le {c C ca C₂ p E x y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (hca : 0 < ca) (hca1 : ca ≤ 1) (hC₂ : 1 ≤ C₂) (hp : 2 ≤ p)
    (hx0 : p * Real.log c - E ≤ x) (hx1 : x ≤ p * (Real.log C + Real.log p / 2) + E)
    (hy0 : Real.log ca - 1 ≤ y) (hy1 : y ≤ Real.log C₂ + 1) :
    |x - p / 2 * y| ≤ E + max C (Real.log C - Real.log c + (Real.log C₂ - Real.log ca) / 2 + 1) *
      p * Real.log (1 + p) := by
  set K := Real.log C - Real.log c + (Real.log C₂ - Real.log ca) / 2 + 1 with hK
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlc : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
  have hlC₂ : 0 ≤ Real.log C₂ := Real.log_nonneg hC₂
  have hlca : Real.log ca ≤ 0 := Real.log_nonpos hca.le hca1
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ Real.log (1 + p) := by
    refine (Real.le_log_iff_exp_le (by linarith)).2 ?_
    linarith [Real.exp_one_lt_d9]
  have hLp : Real.log p ≤ Real.log (1 + p) := Real.log_le_log (by linarith) (by linarith)
  have hp0 : 0 ≤ p := by linarith
  have hpc := mul_nonpos_of_nonneg_of_nonpos hp0 hlc
  have hpC := mul_nonneg hp0 hlC
  have hpp := mul_nonneg hp0 hlp
  have hx : |x| ≤ E + p * (Real.log C - Real.log c + Real.log p / 2) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hy : |y| ≤ Real.log C₂ - Real.log ca + 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h1 : |x - p / 2 * y| ≤ |x| + p / 2 * |y| := by
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ p / 2)]
  have h2 : p / 2 * |y| ≤ p / 2 * (Real.log C₂ - Real.log ca + 1) :=
    mul_le_mul_of_nonneg_left hy (by linarith)
  have h3 : Real.log C - Real.log c + Real.log p / 2 + (Real.log C₂ - Real.log ca + 1) / 2 ≤
      K * Real.log (1 + p) := by
    have h4 : 0 ≤ Real.log C - Real.log c + (Real.log C₂ - Real.log ca) / 2 + 1 / 2 := by linarith
    have h5 := le_mul_of_one_le_right h4 hL1
    have h6 : K * Real.log (1 + p) = (Real.log C - Real.log c +
        (Real.log C₂ - Real.log ca) / 2 + 1 / 2) * Real.log (1 + p) + Real.log (1 + p) / 2 := by
      rw [hK]
      ring
    linarith
  have h7 : p * (K * Real.log (1 + p)) ≤ max C K * p * Real.log (1 + p) := by
    rw [mul_comm (max C K), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hp0
  have h8 := mul_le_mul_of_nonneg_left h3 hp0
  linarith

/-- The interpolation step of `e.E.near2`: with `r = max {p, 2 + h^{−1/2}}` and
`θ = (p − 2)/(r − 2)`, `θ (δ_r + C₀ h⁻¹ A_d(r)) ≤ δ_p (1 + C h^{−1/2})`. -/
theorem ljflat_near_two_le (d : ℕ) {p h C₀ C : ℝ} (hp : 2 < p) (hh : 1 ≤ h) (hC₀ : 0 ≤ C₀)
    (hC : 1 / 2 + 3 / 2 * C₀ * (d + 3) ≤ C) :
    (p - 2) / (max p (2 + (Real.sqrt h)⁻¹) - 2) *
        (growthExponent d (max p (2 + (Real.sqrt h)⁻¹)) - max p (2 + (Real.sqrt h)⁻¹) / 2 +
          C₀ / h * growthExponent d (max p (2 + (Real.sqrt h)⁻¹))) ≤
      (growthExponent d p - p / 2) * (1 + C / Real.sqrt h) := by
  set s := (Real.sqrt h)⁻¹ with hs
  set r := max p (2 + s) with hr
  have hsq : 1 ≤ Real.sqrt h := Real.one_le_sqrt.2 hh
  have hs0 : 0 < s := inv_pos.2 (zero_lt_one.trans_le hsq)
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hsq
  have hhs : h = (s ^ 2)⁻¹ := by
    rw [hs, inv_pow, inv_inv, Real.sq_sqrt (zero_le_one.trans hh)]
  have hrs : 2 + s ≤ r := le_max_right _ _
  have hr2 : 0 < r - 2 := by linarith
  have hrp : r ≤ p * (1 + s / 2) := by
    have h1 : 2 * s ≤ p * s := mul_le_mul_of_nonneg_right hp.le hs0.le
    exact max_le (le_mul_of_one_le_right (by linarith) (by linarith)) (by linarith)
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have heq : (p - 2) / (r - 2) * (growthExponent d r - r / 2 + C₀ / h * growthExponent d r) =
      (p - 2) / (2 * ((d : ℝ) + 2)) *
        (r * (1 + C₀ * (s ^ 2 + s ^ 2 * ((d : ℝ) + 2) / (r - 2)))) := by
    have hr0 : r - 2 ≠ 0 := hr2.ne'
    unfold growthExponent
    rw [hhs, div_inv_eq_mul]
    field_simp
    ring
  have hp' : (growthExponent d p - p / 2) * (1 + C / Real.sqrt h) =
      (p - 2) / (2 * ((d : ℝ) + 2)) * (p * (1 + C * s)) := by
    unfold growthExponent
    rw [div_eq_mul_inv C, ← hs]
    field_simp
    ring
  rw [heq, hp']
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (by positivity))
  have h1 : s ^ 2 + s ^ 2 * ((d : ℝ) + 2) / (r - 2) ≤ ((d : ℝ) + 3) * s := by
    have h2 : s ^ 2 ≤ s := by
      rw [sq]
      exact mul_le_of_le_one_left hs0.le hs1
    have h3 : s ^ 2 * ((d : ℝ) + 2) / (r - 2) ≤ s * ((d : ℝ) + 2) := by
      rw [div_le_iff₀ hr2, sq, mul_assoc, mul_assoc, mul_comm ((d : ℝ) + 2)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) hd2.le) hs0.le
    linarith
  set k : ℝ := C₀ * ((d : ℝ) + 3) with hk
  have hk0 : 0 ≤ k := mul_nonneg hC₀ (by positivity)
  have h4 : 1 + C₀ * (s ^ 2 + s ^ 2 * ((d : ℝ) + 2) / (r - 2)) ≤ 1 + k * s := by
    have := mul_le_mul_of_nonneg_left h1 hC₀
    rw [hk, mul_assoc]
    linarith
  have h5 : (1 + s / 2) * (1 + k * s) ≤ 1 + C * s := by
    have h6 : k * s * s ≤ k * s := mul_le_of_le_one_right (mul_nonneg hk0 hs0.le) hs1
    have h7 : (1 / 2 + 3 / 2 * k) * s ≤ C * s :=
      mul_le_mul_of_nonneg_right (by rw [hk, ← mul_assoc]; exact hC) hs0.le
    linarith
  calc r * (1 + C₀ * (s ^ 2 + s ^ 2 * ((d : ℝ) + 2) / (r - 2)))
      ≤ p * (1 + s / 2) * (1 + k * s) :=
        mul_le_mul hrp h4 (add_nonneg zero_le_one (mul_nonneg hC₀ (add_nonneg (sq_nonneg _)
          (div_nonneg (mul_nonneg (sq_nonneg _) hd2.le) hr2.le))))
          (mul_nonneg (by linarith) (by linarith))
    _ = p * ((1 + s / 2) * (1 + k * s)) := by ring
    _ ≤ p * (1 + C * s) := mul_le_mul_of_nonneg_left h5 (by linarith)

private theorem ljflat_tendsto_affine_div {H : ℕ → ℝ} (hH : Tendsto H atTop atTop) (s K : ℝ)
    {t : ℝ} (L : ℝ) (ht : t ≠ 0) :
    Tendsto (fun N ↦ (s * H N + K) / (t * H N + L)) atTop (𝓝 (s / t)) := by
  have h1 : ∀ a b : ℝ, Tendsto (fun N ↦ a + b / H N) atTop (𝓝 a) := fun a b ↦ by
    simpa using (tendsto_const_nhds (x := a)).add (hH.const_div_atTop b)
  refine ((h1 s K).div (h1 t L) ht).congr' ?_
  filter_upwards [hH.eventually_gt_atTop 0] with N hN
  rw [Pi.div_apply, add_div' _ _ _ hN.ne', add_div' _ _ _ hN.ne',
    div_div_div_cancel_right₀ hN.ne']

/-- The limits of the ratios in `e.E.path.ratio`, from `a_N ≥ 0` and the two-sided bounds on
`a_N` and `b_N` at the heights `H_N → ∞`. -/
theorem ljflat_eventually_ratio {H a b : ℕ → ℝ} (hH : Tendsto H atTop atTop) {u v X Y K L : ℝ}
    (hY : 0 ≤ Y) (hYv : Y < v) (ha0 : ∀ N, 0 ≤ a N)
    (ha : ∀ N, |a N - u * H N| ≤ X * H N + K) (hb : ∀ N, |b N - v * H N| ≤ Y * H N + L)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, (u - X) / (v + Y) - ε ≤ a N / b N ∧ a N / b N ≤ (u + X) / (v - Y) + ε := by
  have hlo := (ljflat_tendsto_affine_div hH (u - X) (-K) L
    (by linarith : v + Y ≠ 0)).eventually_const_le (sub_lt_self _ hε)
  have hhi := (ljflat_tendsto_affine_div hH (u + X) K (-L)
    (by linarith : v - Y ≠ 0)).eventually_le_const (lt_add_of_pos_right _ hε)
  filter_upwards [hlo, hhi, (hH.const_mul_atTop (sub_pos.2 hYv)).eventually_gt_atTop L]
    with N h1 h2 h3
  have hA := abs_le.1 (ha N)
  have hB := abs_le.1 (hb N)
  have hb0 : 0 < b N := by linarith
  have hden : 0 < (v - Y) * H N + -L := by linarith
  constructor
  · refine h1.trans ?_
    rcases le_total ((u - X) * H N + -K) 0 with hneg | hpos
    · exact (div_nonpos_of_nonpos_of_nonneg hneg (by linarith)).trans
        (div_nonneg (ha0 N) hb0.le)
    · exact div_le_div₀ (ha0 N) (by linarith) hb0 (by linarith)
  · refine le_trans ?_ h2
    exact div_le_div₀ (by linarith [ha0 N]) (by linarith) hden (by linarith)

end LagrangianIntermittency.PathMoments
