module

public import AnomalousScaling.Ext.Statements.TreeMaximal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A moment bound of linear growth on a regular tree

If the mean square oscillation of `f` below every node of a regular tree is at most the mean of a
weight `W`, and `f` has mean zero, then `‖f‖_q ≤ C q ‖W‖_{q/2}^{1/2}` for all `q ≥ 2`, with `C`
depending only on the number of children (`expect_rpow_le`). The inequalities of
`TreeMaximal` at the level `r` are integrated against powers of `r`. The constant stays bounded as
`q` decreases to two, since the weight enters only through its means.
-/

public section

open Finset MeasureTheory Set
open scoped BigOperators

namespace AnomalousScaling.RegularTree

/-! ### Integration over the levels -/

private theorem integral_level {t p : ℝ} (ht : 0 ≤ t) (hp : 0 < p) :
    IntegrableOn (fun r : ℝ ↦ r ^ (p - 1) * if r < t then (1 : ℝ) else 0) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * (if r < t then (1 : ℝ) else 0) = t ^ p / p := by
  have hfun : (fun r : ℝ ↦ r ^ (p - 1) * if r < t then (1 : ℝ) else 0) =
      (Iio t).indicator fun r ↦ r ^ (p - 1) := by
    funext r
    by_cases h : r < t <;> simp [h]
  have hset : Iio t ∩ Ioi (0 : ℝ) = Ioo 0 t := by
    ext r
    simp [and_comm]
  have hI : IntegrableOn (fun r : ℝ ↦ r ^ (p - 1)) (Ioo 0 t) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self
  constructor
  · rw [hfun, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, hset]
    exact hI
  · rw [hfun, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      integral_rpow (.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]

private theorem integral_excess {t p : ℝ} (ht : 0 ≤ t) (hp : 0 < p) :
    IntegrableOn (fun r : ℝ ↦ r ^ (p - 1) * (max (t - r) 0) ^ 2) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * (max (t - r) 0) ^ 2 =
        2 * t ^ (p + 2) / (p * (p + 1) * (p + 2)) := by
  have hfun : (fun r : ℝ ↦ r ^ (p - 1) * (max (t - r) 0) ^ 2) =
      (Iic t).indicator fun r ↦ r ^ (p - 1) * (t - r) ^ 2 := by
    funext r
    by_cases h : r ≤ t
    · simp [h]
    · simp [h, (not_le.1 h).le]
  have hset : Iic t ∩ Ioi (0 : ℝ) = Ioc 0 t := by
    ext r
    simp [and_comm]
  have hexp : ∀ r ∈ Ioc (0 : ℝ) t, r ^ (p - 1) * (t - r) ^ 2 =
      t ^ 2 * r ^ (p - 1) - 2 * t * r ^ p + r ^ (p + 1) := by
    intro r hr
    have h1 : r ^ p = r ^ (p - 1) * r := by
      rw [← Real.rpow_add_one hr.1.ne', sub_add_cancel]
    rw [Real.rpow_add_one hr.1.ne', h1]
    ring
  have h1 : IntervalIntegrable (fun r : ℝ ↦ t ^ 2 * r ^ (p - 1)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have h2 : IntervalIntegrable (fun r : ℝ ↦ 2 * t * r ^ p) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have h3 : IntervalIntegrable (fun r : ℝ ↦ r ^ (p + 1)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  constructor
  · rw [hfun, IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, hset]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 ((h1.sub h2).add h3)).congr_fun
      (fun r hr ↦ (hexp r hr).symm) measurableSet_Ioc
  · rw [hfun, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      hset, setIntegral_congr_fun measurableSet_Ioc hexp, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (.inl (by linarith)), integral_rpow (.inl (by linarith)),
      integral_rpow (.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp.ne',
      Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    rcases ht.eq_or_lt with rfl | ht
    · rw [Real.zero_rpow hp.ne', Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
        Real.zero_rpow (by linarith)]
      ring
    · have e1 : t ^ (p + 1) = t ^ p * t := Real.rpow_add_one ht.ne' _
      have e2 : t ^ (p + 1 + 1) = t ^ p * t ^ 2 := by
        rw [Real.rpow_add_one ht.ne', e1]
        ring
      have e3 : t ^ (p + 2) = t ^ p * t ^ 2 := by
        rw [← e2]
        congr 1
        ring
      rw [e1, e2, e3]
      field_simp
      ring

variable {X : Type*} [Fintype X]

private theorem integral_expect {g : X → ℝ → ℝ} (hg : ∀ x, IntegrableOn (g x) (Ioi 0)) :
    IntegrableOn (fun r ↦ 𝔼 x, g x r) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), 𝔼 x, g x r = 𝔼 x, ∫ r in Ioi (0 : ℝ), g x r := by
  simp only [Fintype.expect_eq_sum_div_card]
  refine ⟨(integrable_finsetSum _ fun x _ ↦ hg x).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun x _ ↦ hg x]

/-- The integrated form of a weak-type inequality with constant one. -/
private theorem expect_rpow_le_of_weak {M F : X → ℝ} (hM : ∀ x, 0 ≤ M x) {q : ℝ} (hq : 1 < q)
    (h : ∀ r, 0 < r → r * 𝔼 x, (if r < M x then (1 : ℝ) else 0) ≤
      𝔼 x, if r < M x then F x else 0) :
    𝔼 x, M x ^ q ≤ q / (q - 1) * 𝔼 x, F x * M x ^ (q - 1) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hL := integral_expect fun x ↦ (integral_level (hM x) hq0).1
  have hR := integral_expect fun x ↦ (integral_level (hM x) hq1).1.const_mul (F x)
  have hmono := setIntegral_mono_on hL.1 hR.1 measurableSet_Ioi fun r (hr : 0 < r) ↦ by
    have e : r ^ (q - 1) = r ^ (q - 1 - 1) * r := by
      rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    calc 𝔼 x, r ^ (q - 1) * (if r < M x then (1 : ℝ) else 0)
        = r ^ (q - 1 - 1) * (r * 𝔼 x, (if r < M x then (1 : ℝ) else 0)) := by
          rw [← Finset.mul_expect, e, mul_assoc]
      _ ≤ r ^ (q - 1 - 1) * 𝔼 x, (if r < M x then F x else 0) :=
          mul_le_mul_of_nonneg_left (h r hr) (Real.rpow_nonneg hr.le _)
      _ = 𝔼 x, F x * (r ^ (q - 1 - 1) * if r < M x then (1 : ℝ) else 0) := by
          rw [Finset.mul_expect]
          refine Finset.expect_congr rfl fun x _ ↦ ?_
          split_ifs <;> ring
  rw [hL.2, hR.2] at hmono
  simp only [integral_const_mul, (integral_level (hM _) hq0).2, (integral_level (hM _) hq1).2]
    at hmono
  rw [← Finset.expect_div] at hmono
  have hmono' := mul_le_mul_of_nonneg_left hmono hq0.le
  rw [mul_div_cancel₀ _ hq0.ne'] at hmono'
  refine hmono'.trans (le_of_eq ?_)
  rw [Finset.mul_expect, Finset.mul_expect]
  exact Finset.expect_congr rfl fun x _ ↦ by ring

private theorem expect_rpow_le_of_level {M N : X → ℝ} (hM : ∀ x, 0 ≤ M x) (hN : ∀ x, 0 ≤ N x)
    {K q : ℝ} (hq : 0 < q)
    (h : ∀ r, 0 < r → 𝔼 x, (if r < M x then (1 : ℝ) else 0) ≤
      K * 𝔼 x, if r < N x then (1 : ℝ) else 0) :
    𝔼 x, M x ^ q ≤ K * 𝔼 x, N x ^ q := by
  have hL := integral_expect fun x ↦ (integral_level (hM x) hq).1
  have hR := integral_expect fun x ↦ (integral_level (hN x) hq).1.const_mul K
  have hmono := setIntegral_mono_on hL.1 hR.1 measurableSet_Ioi fun r (hr : 0 < r) ↦ by
    have := mul_le_mul_of_nonneg_left (h r hr) (Real.rpow_nonneg hr.le (q - 1))
    rw [Finset.mul_expect] at this
    refine this.trans (le_of_eq ?_)
    rw [Finset.mul_expect, Finset.mul_expect]
    exact Finset.expect_congr rfl fun x _ ↦ by ring
  rw [hL.2, hR.2] at hmono
  simp only [integral_const_mul, (integral_level (hM _) hq).2, (integral_level (hN _) hq).2]
    at hmono
  rw [← Finset.expect_div, ← Finset.mul_expect, ← Finset.expect_div, ← mul_div_assoc] at hmono
  exact (div_le_div_iff_of_pos_right hq).1 hmono

private theorem expect_rpow_le_of_excess {F M W : X → ℝ} (hF : ∀ x, 0 ≤ F x) (hM : ∀ x, 0 ≤ M x)
    {q : ℝ} (hq : 2 < q)
    (h : ∀ r, 0 < r → 𝔼 x, (max (F x - r) 0) ^ 2 ≤ 𝔼 x, if r < M x then W x else 0) :
    𝔼 x, F x ^ q ≤ q * (q - 1) / 2 * 𝔼 x, W x * M x ^ (q - 2) := by
  have hp : 0 < q - 2 := by linarith
  have hL := integral_expect fun x ↦ (integral_excess (hF x) hp).1
  have hR := integral_expect fun x ↦ (integral_level (hM x) hp).1.const_mul (W x)
  have hmono := setIntegral_mono_on hL.1 hR.1 measurableSet_Ioi fun r (hr : 0 < r) ↦ by
    have := mul_le_mul_of_nonneg_left (h r hr) (Real.rpow_nonneg hr.le (q - 2 - 1))
    rw [Finset.mul_expect] at this
    refine this.trans (le_of_eq ?_)
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring
  rw [hL.2, hR.2] at hmono
  simp only [integral_const_mul, (integral_excess (hF _) hp).2, (integral_level (hM _) hp).2,
    sub_add_cancel] at hmono
  have hc : 0 < q * (q - 1) * (q - 2) / 2 :=
    div_pos (mul_pos (mul_pos (by linarith) (by linarith)) hp) two_pos
  have hmono' := mul_le_mul_of_nonneg_left hmono hc.le
  rw [Finset.mul_expect, Finset.mul_expect] at hmono'
  have hq1 : q - 1 ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  refine le_of_eq_of_le (Finset.expect_congr rfl fun x _ ↦ ?_) (hmono'.trans_eq ?_)
  · rw [show q - 2 + 1 = q - 1 by ring]
    field_simp
  · rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    field_simp

/-- Hölder's inequality for the uniform mean. -/
private theorem expect_mul_le [Nonempty X] {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {a b : ℝ} (hab : a.HolderConjugate b) :
    𝔼 x, f x * g x ≤ (𝔼 x, f x ^ a) ^ (1 / a) * (𝔼 x, g x ^ b) ^ (1 / b) := by
  have hK : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ hab (fun x _ ↦ hf x) (fun x _ ↦ hg x)
  simp only [Fintype.expect_eq_sum_div_card]
  rw [Real.div_rpow (sum_nonneg fun x _ ↦ Real.rpow_nonneg (hf x) _) hK.le,
    Real.div_rpow (sum_nonneg fun x _ ↦ Real.rpow_nonneg (hg x) _) hK.le, div_mul_div_comm,
    ← Real.rpow_add hK, one_div, one_div, hab.inv_add_inv_eq_one, Real.rpow_one]
  rw [one_div, one_div] at h
  exact div_le_div_of_nonneg_right h hK.le

/-- `x ≤ c x^{1-θ}` gives `x^θ ≤ c`. -/
private theorem rpow_le_of_le_mul_rpow {x c θ : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hθ : 0 < θ)
    (h : x ≤ c * x ^ (1 - θ)) : x ^ θ ≤ c := by
  rcases hx.eq_or_lt with rfl | hx
  · rwa [Real.zero_rpow hθ.ne']
  · have hpos : 0 < x ^ (1 - θ) := Real.rpow_pos_of_pos hx _
    refine le_of_mul_le_mul_right ?_ hpos
    rwa [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Doob's inequality `‖nodeMax f‖_q ≤ q/(q-1) ‖f‖_q`. -/
theorem expect_nodeMax_rpow_le (n : ℕ) (f : (Fin n → ι) → ℝ) {q : ℝ} (hq : 1 < q) :
    𝔼 x, nodeMax n f x ^ q ≤ (q / (q - 1)) ^ q * 𝔼 x, |f x| ^ q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  set N := 𝔼 x, nodeMax n f x ^ q with hN
  set A := 𝔼 x, |f x| ^ q with hA
  have hN0 : 0 ≤ N := expect_nonneg fun x _ ↦ Real.rpow_nonneg (nodeMax_nonneg n f x) _
  have hA0 : 0 ≤ A := expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hc : 0 ≤ q / (q - 1) := (div_pos hq0 hq1).le
  have hweak := expect_rpow_le_of_weak (nodeMax_nonneg n f) (F := fun x ↦ |f x|) hq
    fun r hr ↦ mul_expect_nodeMax_le n f hr.le
  have hconj : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have hholder := expect_mul_le (fun x ↦ abs_nonneg (f x))
    (fun x ↦ Real.rpow_nonneg (nodeMax_nonneg n f x) (q - 1)) hconj
  simp only [← Real.rpow_mul (nodeMax_nonneg n f _), mul_div_cancel₀ _ hq1.ne'] at hholder
  rw [← hA, ← hN, one_div_div, sub_div, div_self hq0.ne'] at hholder
  have hroot : N ^ (1 / q) ≤ q / (q - 1) * A ^ (1 / q) := by
    refine rpow_le_of_le_mul_rpow hN0 (mul_nonneg hc (Real.rpow_nonneg hA0 _)) (by positivity) ?_
    rw [mul_assoc]
    exact hweak.trans (mul_le_mul_of_nonneg_left hholder hc)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hN0 _) hroot hq0.le
  rwa [Real.mul_rpow hc (Real.rpow_nonneg hA0 _), ← Real.rpow_mul hN0, ← Real.rpow_mul hA0,
    one_div, inv_mul_cancel₀ hq0.ne', Real.rpow_one, Real.rpow_one] at h

private theorem conjExponent_rpow_le {q : ℝ} (hq : 2 ≤ q) : (q / (q - 1)) ^ (q - 2) ≤ 3 := by
  have hq1 : 0 < q - 1 := by linarith
  have h1 : q / (q - 1) ≤ Real.exp (1 / (q - 1)) := by
    refine le_of_eq_of_le ?_ (Real.add_one_le_exp _)
    field_simp
    ring
  calc (q / (q - 1)) ^ (q - 2) ≤ Real.exp (1 / (q - 1)) ^ (q - 2) :=
        Real.rpow_le_rpow (div_pos (by linarith) hq1).le h1 (by linarith)
    _ = Real.exp ((q - 2) / (q - 1)) := by
        rw [← Real.exp_mul]
        congr 1
        ring
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 ((div_le_one hq1).2 (by linarith))
    _ ≤ 3 := Real.exp_one_lt_three.le

/-- If the mean square oscillation of `f` below every node is at most the mean of `W`, and `f` has
mean zero, then `‖f‖_q² ≤ 2 |ι| q² ‖W‖_{q/2}` for all `q ≥ 2`. -/
theorem expect_rpow_le {n : ℕ} {f W : (Fin n → ι) → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hosc : OscillationLE n f W) (hf : 𝔼 x, f x = 0) {q : ℝ} (hq : 2 ≤ q) :
    (𝔼 x, |f x| ^ q) ^ (2 / q) ≤
      2 * Fintype.card ι * q ^ 2 * (𝔼 x, W x ^ (q / 2)) ^ (2 / q) := by
  have hK : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  set K : ℝ := (Fintype.card ι : ℝ)
  have hq0 : 0 < q := by linarith
  set A := 𝔼 x, |f x| ^ q with hA
  set B := 𝔼 x, W x ^ (q / 2) with hB
  have hA0 : 0 ≤ A := expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hB0 : 0 ≤ B := expect_nonneg fun x _ ↦ Real.rpow_nonneg (hW x) _
  have hexcess : ∀ r, 0 ≤ r → 𝔼 x, (max (|f x| - r) 0) ^ 2 ≤
      𝔼 x, if r < childMax n f x then W x else 0 := fun r hr ↦
    expect_excess_sq_le n f W hW hosc (by rwa [hf, abs_zero])
  rcases hq.eq_or_lt with rfl | hq2
  · have h0 : A ≤ B := by
      have h := (hexcess 0 le_rfl).trans (expect_le_expect (g := W) fun x _ ↦ by
        split_ifs
        exacts [le_rfl, hW x])
      simp only [sub_zero, fun x ↦ max_eq_left (abs_nonneg (f x))] at h
      rw [hA, hB]
      simpa only [Real.rpow_two, div_self (two_ne_zero' ℝ), Real.rpow_one] using h
    rw [div_self two_ne_zero, Real.rpow_one, Real.rpow_one]
    nlinarith
  have hp : 0 < q - 2 := by linarith
  set V := 𝔼 x, childMax n f x ^ q with hV
  have hV0 : 0 ≤ V := expect_nonneg fun x _ ↦ Real.rpow_nonneg (childMax_nonneg n f x) _
  have hc : 0 ≤ q / (q - 1) := (div_pos hq0 (by linarith)).le
  have hVA : V ≤ K * ((q / (q - 1)) ^ q * A) :=
    (expect_rpow_le_of_level (childMax_nonneg n f) (nodeMax_nonneg n f) hq0
      fun r hr ↦ expect_childMax_le n f hr.le).trans
      (mul_le_mul_of_nonneg_left (expect_nodeMax_rpow_le n f (by linarith)) (by linarith))
  have hθ : 0 ≤ (q - 2) / q := (div_pos hp hq0).le
  have hθ1 : (q - 2) / q ≤ 1 := (div_le_one hq0).2 (by linarith)
  have hVr : V ^ ((q - 2) / q) ≤ 3 * K * A ^ (1 - 2 / q) := by
    refine (Real.rpow_le_rpow hV0 hVA hθ).trans ?_
    rw [Real.mul_rpow (by linarith) (mul_nonneg (Real.rpow_nonneg hc _) hA0),
      Real.mul_rpow (Real.rpow_nonneg hc _) hA0, ← Real.rpow_mul hc, mul_div_cancel₀ _ hq0.ne',
      show (q - 2) / q = 1 - 2 / q by rw [sub_div, div_self hq0.ne']]
    have h1 : K ^ (1 - 2 / q) ≤ K := by
      rw [sub_div, div_self hq0.ne'] at hθ1
      exact (Real.rpow_le_rpow_of_exponent_le hK hθ1).trans_eq (Real.rpow_one K)
    calc K ^ (1 - 2 / q) * ((q / (q - 1)) ^ (q - 2) * A ^ (1 - 2 / q))
        ≤ K * (3 * A ^ (1 - 2 / q)) := by
          refine mul_le_mul h1 ?_ (mul_nonneg (Real.rpow_nonneg hc _) (Real.rpow_nonneg hA0 _))
            (by linarith)
          exact mul_le_mul_of_nonneg_right (conjExponent_rpow_le hq) (Real.rpow_nonneg hA0 _)
      _ = _ := by ring
  have hconj : (q / 2).HolderConjugate (q / (q - 2)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div two_pos).2 hq2, ?_⟩
    rw [inv_div, inv_div, ← add_div, add_sub_cancel, div_self hq0.ne']
  have hholder := expect_mul_le hW
    (fun x ↦ Real.rpow_nonneg (childMax_nonneg n f x) (q - 2)) hconj
  simp only [← Real.rpow_mul (childMax_nonneg n f _), mul_div_cancel₀ _ hp.ne'] at hholder
  rw [← hB, ← hV, one_div_div, one_div_div] at hholder
  have hmain := expect_rpow_le_of_excess (fun x ↦ abs_nonneg (f x)) (childMax_nonneg n f) hq2
    fun r hr ↦ hexcess r hr.le
  rw [← hA] at hmain
  have hBr : 0 ≤ B ^ (2 / q) := Real.rpow_nonneg hB0 _
  have hC : 0 ≤ q * (q - 1) / 2 := by nlinarith
  refine rpow_le_of_le_mul_rpow hA0 (by positivity) (by positivity) ?_
  calc A ≤ q * (q - 1) / 2 * (B ^ (2 / q) * (3 * K * A ^ (1 - 2 / q))) :=
        hmain.trans (mul_le_mul_of_nonneg_left
          (hholder.trans (mul_le_mul_of_nonneg_left hVr hBr)) hC)
    _ = 3 / 2 * (q * (q - 1)) * (K * B ^ (2 / q) * A ^ (1 - 2 / q)) := by ring
    _ ≤ 2 * q ^ 2 * (K * B ^ (2 / q) * A ^ (1 - 2 / q)) := by
        refine mul_le_mul_of_nonneg_right (by nlinarith) ?_
        have := Real.rpow_nonneg hA0 (1 - 2 / q)
        positivity
    _ = _ := by ring

end AnomalousScaling.RegularTree
