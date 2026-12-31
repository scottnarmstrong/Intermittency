module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! A von Bahr–Esseen estimate for real, conditionally centered increments. -/

public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos.Energy

private theorem abs_rpow_slope (q x : ℝ) (hq : 1 < q) :
    |x| ^ (q - 2) * x = if 0 ≤ x then |x| ^ (q - 1) else -|x| ^ (q - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (sub_ne_zero.mpr hq.ne')]
  have h : |x| ^ (q - 2) * |x| = |x| ^ (q - 1) := by
    conv_lhs => arg 2; rw [← Real.rpow_one |x|]
    rw [← Real.rpow_add (abs_pos.mpr hx)]
    congr 1
    ring
  by_cases hx' : 0 ≤ x
  · rw [ite_eq_left hx', ← h, abs_of_nonneg hx']
  · rw [ite_eq_right hx', ← h, abs_of_neg (lt_of_not_ge hx'), mul_neg, neg_neg]

private theorem abs_rpow_diff_le {r a b : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ r - b ^ r| ≤ |a - b| ^ r := by
  wlog hab : b ≤ a generalizing a b
  · simpa only [abs_sub_comm] using this (a := b) (b := a) hb ha (le_of_not_ge hab)
  have h := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hab) hb hr hr'
  rw [sub_add_cancel] at h
  rw [abs_of_nonneg (sub_nonneg.mpr hab),
    abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hab hr)), sub_le_iff_le_add]
  simpa only [add_comm] using h

private theorem abs_rpow_slope_sub_le {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2) (x z : ℝ) :
    abs (|z| ^ (q - 2) * z - |x| ^ (q - 2) * x) ≤ 2 * |z - x| ^ (q - 1) := by
  have hr : 0 ≤ q - 1 := by linarith
  have hr' : q - 1 ≤ 1 := by linarith
  rw [abs_rpow_slope q z hq, abs_rpow_slope q x hq]
  by_cases hx : 0 ≤ x <;> by_cases hz : 0 ≤ z <;> simp only [hx, hz, ite_true, ite_false]
  · rw [abs_of_nonneg hx, abs_of_nonneg hz]
    exact (abs_rpow_diff_le hr hr' hz hx).trans (by have := Real.rpow_nonneg (abs_nonneg (z - x)) (q - 1); linarith)
  · rw [abs_of_nonneg hx, abs_of_neg (lt_of_not_ge hz),
      show -(-z) ^ (q - 1) - x ^ (q - 1) = -((-z) ^ (q - 1) + x ^ (q - 1)) by ring,
      abs_neg, abs_of_nonpos (by linarith : z - x ≤ 0), neg_sub]
    rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hx _))]
    have h₁ := Real.rpow_le_rpow (show 0 ≤ -z by linarith) (show -z ≤ x - z by linarith) hr
    have h₂ := Real.rpow_le_rpow hx (show x ≤ x - z by linarith) hr
    linarith
  · rw [abs_of_neg (lt_of_not_ge hx), abs_of_nonneg hz, sub_neg_eq_add,
      abs_of_nonneg (by linarith : 0 ≤ z - x)]
    rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg hz _) (Real.rpow_nonneg (by linarith) _))]
    have h₁ := Real.rpow_le_rpow hz (show z ≤ z - x by linarith) hr
    have h₂ := Real.rpow_le_rpow (show 0 ≤ -x by linarith) (show -x ≤ z - x by linarith) hr
    linarith
  · rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hz), neg_sub_neg]
    have h := abs_rpow_diff_le hr hr' (show 0 ≤ -x by linarith) (show 0 ≤ -z by linarith)
    rw [neg_sub_neg] at h
    exact h.trans (by have := Real.rpow_nonneg (abs_nonneg (z - x)) (q - 1); linarith)

private theorem abs_add_rpow_le (x y : ℝ) {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2) :
    |x + y| ^ q ≤ |x| ^ q + q * (|x| ^ (q - 2) * x) * y + 2 * |y| ^ q := by
  obtain rfl | hy := eq_or_ne y 0
  · simp [Real.zero_rpow (by positivity : q ≠ 0)]
  let F (t : ℝ) := |x| ^ q + (q * (|x| ^ (q - 2) * x) * y) * t +
    (2 * |y| ^ q) * |t| ^ q - |x + t * y| ^ q
  have hD (t : ℝ) : HasDerivAt F
      (q * (|x| ^ (q - 2) * x) * y + (2 * |y| ^ q) * (q * |t| ^ (q - 2) * t) -
        (q * |x + t * y| ^ (q - 2) * (x + t * y)) * y) t := by
    convert
      ((((hasDerivAt_id t).const_mul (q * (|x| ^ (q - 2) * x) * y)).const_add (|x| ^ q)).add
        ((hasDerivAt_abs_rpow t hq).const_mul (2 * |y| ^ q))).sub
        ((hasDerivAt_abs_rpow (x + t * y) hq).comp t (((hasDerivAt_id t).mul_const y).const_add x)) using 1
    · rfl
    · rw [mul_one, one_mul]
  have hmon : MonotoneOn F (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hD t).continuousAt.continuousWithinAt)
      (fun t _ => (hD t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hD t).deriv]
    let s (z : ℝ) := |z| ^ (q - 2) * z
    have h := abs_rpow_slope_sub_le hq hq' x (x + t * y)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1,
      Real.mul_rpow ht.1.le (abs_nonneg _)] at h
    have hmul : (s (x + t * y) - s x) * y * q ≤
        2 * (t ^ (q - 1) * |y| ^ (q - 1)) * |y| * q :=
      (mul_le_mul_of_nonneg_right (le_abs_self ((s (x + t * y) - s x) * y))
      (show 0 ≤ q by linarith)).trans ?_
    swap
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg _))
        (show 0 ≤ q by linarith)
    have hpow : |y| ^ (q - 1) * |y| = |y| ^ q := by
      conv_lhs => arg 2; rw [← Real.rpow_one |y|]
      rw [← Real.rpow_add (abs_pos.mpr hy), sub_add_cancel]
    rw [show 2 * (t ^ (q - 1) * |y| ^ (q - 1)) * |y| * q =
      2 * t ^ (q - 1) * (|y| ^ (q - 1) * |y|) * q by ring, hpow] at hmul
    rw [show q * |t| ^ (q - 2) * t = q * (|t| ^ (q - 2) * t) by ring,
      abs_rpow_slope q t hq, ite_eq_left ht.1.le, abs_of_pos ht.1,
      show q * |x + t * y| ^ (q - 2) * (x + t * y) = q * s (x + t * y) by dsimp only [s]; ring,
      ← mul_assoc q]
    linarith only [hmul]
  have h := hmon (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩) zero_le_one
  dsimp only [F] at h
  simp only [zero_mul, mul_zero, abs_zero, Real.zero_rpow (by positivity : q ≠ 0),
    abs_one, Real.one_rpow, one_mul, mul_one, add_zero, sub_self] at h
  exact sub_nonneg.mp h


/-- Adding an increment with conditional mean zero increases the absolute moment by
at most twice the absolute moment of that increment. -/
theorem integral_abs_add_rpow_le_of_condExp_eq_zero {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {f g : Ω → ℝ} {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2)
    (hf : AEStronglyMeasurable[m] f P) (hfp : MemLp f (ENNReal.ofReal q) P)
    (hgp : MemLp g (ENNReal.ofReal q) P) (hg : P[g | m] =ᵐ[P] 0) :
    (∫ ω, |f ω + g ω| ^ q ∂P) ≤ (∫ ω, |f ω| ^ q ∂P) + 2 * ∫ ω, |g ω| ^ q ∂P := by
  let c : Ω → ℝ := fun ω => |f ω| ^ (q - 2) * f ω
  have hc : AEStronglyMeasurable[m] c P := by
    have hp := Real.continuous_rpow_const (sub_nonneg.mpr hq.le)
    have hcont : Continuous fun x : ℝ => (max x 0) ^ (q - 1) - (max (-x) 0) ^ (q - 1) :=
      (hp.comp (continuous_id.max continuous_const)).sub
        (hp.comp (continuous_id.neg.max continuous_const))
    refine (hcont.comp_aestronglyMeasurable hf).congr (.of_forall fun ω => ?_)
    change _ = |f ω| ^ (q - 2) * f ω
    rw [abs_rpow_slope q _ hq]
    by_cases h : 0 ≤ f ω
    · simp only [max_eq_left h, max_eq_right (neg_nonpos.mpr h), ite_eq_left h,
        abs_of_nonneg h, Real.zero_rpow (sub_ne_zero.mpr hq.ne'), sub_zero]
    · have h' := lt_of_not_ge h
      simp only [max_eq_right h'.le, max_eq_left (neg_nonneg.mpr h'.le), ite_eq_right h,
        abs_of_neg h', Real.zero_rpow (sub_ne_zero.mpr hq.ne'), zero_sub]
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp0 : ENNReal.ofReal q ≠ 0 := by simp [hq0]
  have hfi : Integrable (fun ω => |f ω| ^ q) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      hfp.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hgi : Integrable (fun ω => |g ω| ^ q) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      hgp.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hsum : Integrable (fun ω => |f ω + g ω| ^ q) P := by
    simpa only [Pi.add_apply, Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      (hfp.add hgp).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hcg : Integrable (c * g) P := by
    refine (hfi.add hgi).mono' ((hc.mono hm).mul hgp.aestronglyMeasurable) (.of_forall fun ω => ?_)
    change |c ω * g ω| ≤ |f ω| ^ q + |g ω| ^ q
    rw [abs_mul, show |c ω| = |f ω| ^ (q - 1) by
      dsimp only [c]
      rw [abs_rpow_slope q (f ω) hq]
      split
      · exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]]
    calc
      _ ≤ (max |f ω| |g ω|) ^ (q - 1) * max |f ω| |g ω| :=
        mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) (by linarith))
          (le_max_right _ _) (abs_nonneg _) (Real.rpow_nonneg ((abs_nonneg _).trans (le_max_left _ _)) _)
      _ = (max |f ω| |g ω|) ^ q := by
        conv_lhs => arg 2; rw [← Real.rpow_one (max |f ω| |g ω|)]
        rw [← Real.rpow_add' ((abs_nonneg _).trans (le_max_left _ _)) (by linarith : q - 1 + 1 ≠ 0),
          sub_add_cancel]
      _ ≤ _ := by
        rcases le_total |f ω| |g ω| with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hc0 : ∫ ω, (c * g) ω ∂P = 0 := by
    rw [← integral_condExp hm]
    have hgi' := hgp.integrable (by simpa using hq.le)
    calc
      _ = ∫ ω, (c * P[g | m]) ω ∂P :=
        integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hc hcg hgi')
      _ = 0 := by
        rw [← integral_zero Ω ℝ]
        exact integral_congr_ae (hg.mono fun ω hω => by simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero])
  have hle : (∫ ω, |f ω + g ω| ^ q ∂P) ≤
      ∫ ω, (|f ω| ^ q + q * (c * g) ω + 2 * |g ω| ^ q) ∂P :=
    integral_mono hsum ((hfi.add (hcg.const_mul q)).add (hgi.const_mul 2)) fun ω => by
      simpa only [c, Pi.mul_apply, ← mul_assoc] using abs_add_rpow_le (f ω) (g ω) hq hq'
  have houter := integral_add (hfi.add (hcg.const_mul q)) (hgi.const_mul 2)
  have hinner := integral_add hfi (hcg.const_mul q)
  simp only [Pi.add_apply] at houter
  rw [houter, hinner, integral_const_mul, integral_const_mul, hc0, mul_zero, add_zero] at hle
  exact hle

end MatrixChaos.Energy
