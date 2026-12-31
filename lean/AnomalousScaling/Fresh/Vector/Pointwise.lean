module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Expansions of the even part of `|w ± z|^p`

The deterministic inequalities behind AZ, Lemma 6.3 (`l.fr.vector`). With `q = p / 2`,
`a = |w|²`, `b = w · z` and `c = |z|²` one has `|w ± z|^p = (a + c ± 2b)^q`. The three public
statements are: the fourth-order expansion at a general point for `q ≥ 2`, the same at a unit
vector for `1 ≤ q ≤ 2`, and the comparison (`e.fr.gen`) of the second-order term with its value
at the unit vector.
-/

public section

namespace AnomalousScaling.Fresh.Vector

open Set

/-- One step of the mean value inequality on `[0, v]`, for a function vanishing at `0`. -/
private theorem abs_le_mul_of_hasDerivAt {f f' : ℝ → ℝ} {v B : ℝ}
    (hf : ∀ t ∈ Icc 0 v, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (hB : ∀ t ∈ Icc 0 v, |f' t| ≤ B) : ∀ t ∈ Icc 0 v, |f t| ≤ B * v := by
  intro t ht
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, ht.1.trans ht.2⟩)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (C := B)
    (fun x hx => (hf x hx).hasDerivWithinAt) (fun x hx => hB x (Ico_subset_Icc_self hx)) t ht
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht.2 hB0)

/-- The fourth-order remainder of the even part of `(1 + v)^q` for `0 ≤ v ≤ 1/2`. -/
private theorem abs_evenRemainder_le_small {q v : ℝ} (hq : 1 / 2 ≤ q) (hv0 : 0 ≤ v)
    (hv : v ≤ 1 / 2) :
    |((1 + v) ^ q + (1 - v) ^ q) / 2 - 1 - q * (q - 1) / 2 * v ^ 2|
      ≤ 18 * (max 1 q) ^ 4 * (1 + v) ^ q * v ^ 4 := by
  have hq0 : 0 ≤ q := by linarith
  have hD (r t : ℝ) (ht : t ∈ Icc 0 v) :
      HasDerivAt (fun x : ℝ => (1 + x) ^ r) (r * (1 + t) ^ (r - 1)) t := by
    have h1 : (1 + t) ≠ 0 := by linarith [ht.1]
    simpa using ((hasDerivAt_id t).const_add 1).rpow_const (p := r) (Or.inl h1)
  have hE (r t : ℝ) (ht : t ∈ Icc 0 v) :
      HasDerivAt (fun x : ℝ => (1 - x) ^ r) (-(r * (1 - t) ^ (r - 1))) t := by
    have h1 : (1 - t) ≠ 0 := by linarith [ht.2]
    simpa using ((hasDerivAt_id t).const_sub 1).rpow_const (p := r) (Or.inl h1)
  set M := 18 * (max 1 q) ^ 4 * (1 + v) ^ q with hM
  have h4 : ∀ t ∈ Icc 0 v, |q * (q - 1) * (q - 2) * (q - 3) *
      ((1 + t) ^ (q - 4) + (1 - t) ^ (q - 4)) / 2| ≤ M := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h1t : 1 ≤ 1 + t := by linarith [ht.1]
    have hbig : 1 ≤ (1 + v) ^ q := Real.one_le_rpow (by linarith) hq0
    have hA : (1 + t) ^ (q - 4) ≤ (1 + v) ^ q :=
      (Real.rpow_le_rpow_of_exponent_le h1t (by linarith)).trans
        (Real.rpow_le_rpow (by linarith) (by linarith [ht.2]) hq0)
    have hB : (1 - t) ^ (q - 4) ≤ 16 := by
      rw [Real.rpow_sub ht1, div_le_iff₀ (Real.rpow_pos_of_pos ht1 _),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h2 : (1 / 2 : ℝ) ^ 4 ≤ (1 - t) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [ht.2]) 4
      have h3 : (1 - t) ^ q ≤ 1 := Real.rpow_le_one ht1.le (by linarith [ht.1]) hq0
      norm_num at h2
      linarith
    have hpoly : |q * (q - 1) * (q - 2) * (q - 3)| ≤ 2 * (max 1 q) ^ 4 := by
      by_cases h : 1 ≤ q
      · rw [max_eq_right h]
        have e2 : |q - 2| ≤ q := abs_le.2 ⟨by linarith, by linarith⟩
        have e3 : |q - 3| ≤ 2 * q := abs_le.2 ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (sub_nonneg.2 h)]
        calc q * (q - 1) * |q - 2| * |q - 3| ≤ q * q * q * (2 * q) := by
              gcongr
              linarith
          _ = 2 * q ^ 4 := by ring
      · have e1 : |q - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        have e2 : |q - 2| ≤ 3 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        have e3 : |q - 3| ≤ 5 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        rw [max_eq_left (le_of_not_ge h), abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0]
        calc q * |q - 1| * |q - 2| * |q - 3| ≤ 1 * (1 / 2) * (3 / 2) * (5 / 2) := by
              gcongr
              linarith
          _ ≤ 2 * (1 : ℝ) ^ 4 := by norm_num
    have hA0 : 0 ≤ (1 + t) ^ (q - 4) := Real.rpow_nonneg (by linarith) _
    have hB0 : 0 ≤ (1 - t) ^ (q - 4) := Real.rpow_nonneg ht1.le _
    rw [abs_div, abs_mul, abs_two, abs_of_nonneg (add_nonneg hA0 hB0)]
    have hsum : (1 + t) ^ (q - 4) + (1 - t) ^ (q - 4) ≤ 18 * (1 + v) ^ q := by linarith
    have := mul_le_mul hpoly hsum (add_nonneg hA0 hB0) (by positivity)
    rw [hM]
    linarith
  have h3 := abs_le_mul_of_hasDerivAt
    (f := fun t => q * (q - 1) * (q - 2) * ((1 + t) ^ (q - 3) - (1 - t) ^ (q - 3)) / 2)
    (fun t ht => by
      refine ((((hD (q - 3) t ht).sub (hE (q - 3) t ht)).const_mul
        (q * (q - 1) * (q - 2))).div_const 2).congr_deriv ?_
      rw [show q - 3 - 1 = q - 4 by ring]
      ring)
    (by simp) h4
  have h2 := abs_le_mul_of_hasDerivAt
    (f := fun t => q * (q - 1) * ((1 + t) ^ (q - 2) + (1 - t) ^ (q - 2)) / 2 - q * (q - 1))
    (fun t ht => by
      refine (((((hD (q - 2) t ht).add (hE (q - 2) t ht)).const_mul
        (q * (q - 1))).div_const 2).sub_const (q * (q - 1))).congr_deriv ?_
      rw [show q - 2 - 1 = q - 3 by ring]
      ring)
    (by simp; ring) h3
  have h1 := abs_le_mul_of_hasDerivAt
    (f := fun t => q * ((1 + t) ^ (q - 1) - (1 - t) ^ (q - 1)) / 2 - q * (q - 1) * t)
    (fun t ht => by
      refine (((((hD (q - 1) t ht).sub (hE (q - 1) t ht)).const_mul q).div_const 2).sub
        ((hasDerivAt_id t).const_mul (q * (q - 1)))).congr_deriv ?_
      rw [show q - 1 - 1 = q - 2 by ring]
      ring)
    (by simp) h2
  have h0 := abs_le_mul_of_hasDerivAt
    (f := fun t => ((1 + t) ^ q + (1 - t) ^ q) / 2 - 1 - q * (q - 1) / 2 * t ^ 2)
    (fun t ht => by
      refine (((((hD q t ht).add (hE q t ht)).div_const 2).sub_const 1).sub
        ((hasDerivAt_pow 2 t).const_mul (q * (q - 1) / 2))).congr_deriv ?_
      push_cast
      ring)
    (by simp) h1
  exact (h0 v ⟨hv0, le_rfl⟩).trans_eq (by ring)

/-- The fourth-order remainder of the even part of `(1 + v)^q` on `[-1, 1]`. -/
private theorem abs_evenRemainder_le {q v : ℝ} (hq : 1 / 2 ≤ q) (hv : |v| ≤ 1) :
    |((1 + v) ^ q + (1 - v) ^ q) / 2 - 1 - q * (q - 1) / 2 * v ^ 2|
      ≤ 40 * (max 1 q) ^ 4 * (1 + |v|) ^ q * v ^ 4 := by
  wlog hv0 : 0 ≤ v generalizing v
  · have h := this (v := -v) (by rwa [abs_neg]) (by linarith)
    rw [abs_neg, ← sub_eq_add_neg, sub_neg_eq_add, add_comm ((1 - v) ^ q)] at h
    simpa only [neg_sq, Even.neg_pow (show Even 4 by decide)] using h
  rw [abs_of_nonneg hv0] at hv ⊢
  have hq0 : 0 ≤ q := by linarith
  have hbig : 1 ≤ (1 + v) ^ q := Real.one_le_rpow (by linarith) hq0
  rcases le_or_gt v (1 / 2) with h | h
  · exact (abs_evenRemainder_le_small hq hv0 h).trans (by gcongr; norm_num)
  have hA : (1 - v) ^ q ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hq0
  have hA0 : 0 ≤ (1 - v) ^ q := Real.rpow_nonneg (by linarith) _
  have hm : 1 ≤ max 1 q := le_max_left _ _
  have hq4 : 1 ≤ (max 1 q) ^ 4 := one_le_pow₀ hm
  have hq24 : (max 1 q) ^ 2 ≤ (max 1 q) ^ 4 := pow_le_pow_right₀ hm (by norm_num)
  have h16 : 1 ≤ 16 * v ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) h.le 4
    norm_num at this
    linarith
  have hP : |q * (q - 1) / 2 * v ^ 2| ≤ (max 1 q) ^ 4 / 2 := by
    have h1 : |q - 1| ≤ max 1 q := by
      have := le_max_right (1 : ℝ) q
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hq0, abs_two, abs_of_nonneg (sq_nonneg v)]
    calc q * |q - 1| / 2 * v ^ 2 ≤ max 1 q * max 1 q / 2 * 1 := by
          exact mul_le_mul (div_le_div_of_nonneg_right
            (mul_le_mul (le_max_right _ _) h1 (abs_nonneg _) (zero_le_one.trans hm)) zero_le_two)
            (pow_le_one₀ hv0 hv) (sq_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  have hmain : |((1 + v) ^ q + (1 - v) ^ q) / 2 - 1 - q * (q - 1) / 2 * v ^ 2|
      ≤ 5 / 2 * ((max 1 q) ^ 4 * (1 + v) ^ q) := by
    have h1 : (1 + v) ^ q ≤ (max 1 q) ^ 4 * (1 + v) ^ q := le_mul_of_one_le_left (by positivity) hq4
    have h2 : (max 1 q) ^ 4 ≤ (max 1 q) ^ 4 * (1 + v) ^ q := le_mul_of_one_le_right (by positivity) hbig
    have hP' := abs_le.mp hP
    rw [abs_le]
    constructor <;> linarith
  refine hmain.trans ?_
  have := mul_le_mul_of_nonneg_left h16
    (show 0 ≤ 5 / 2 * ((max 1 q) ^ 4 * (1 + v) ^ q) by positivity)
  linarith

/-- The fourth-order remainder of the even part of `(s + u)^q` at `s > 0`, for `|u| ≤ s`. -/
private theorem abs_even_rpow_remainder_le {q s u : ℝ} (hq : 1 / 2 ≤ q) (hs : 0 < s)
    (hu : |u| ≤ s) :
    |((s + u) ^ q + (s - u) ^ q) / 2 - s ^ q - q * (q - 1) / 2 * s ^ (q - 2) * u ^ 2|
      ≤ 40 * (max 1 q) ^ 4 * (s + |u|) ^ q * (u / s) ^ 4 := by
  obtain ⟨v, rfl⟩ : ∃ v, u = s * v := ⟨u / s, by field_simp⟩
  rw [abs_mul, abs_of_pos hs] at hu ⊢
  have hv : |v| ≤ 1 := le_of_mul_le_mul_left (by rwa [mul_one]) hs
  have hv' := abs_le.1 hv
  have h1 : s + s * v = s * (1 + v) := by ring
  have h2 : s - s * v = s * (1 - v) := by ring
  have h3 : s + s * |v| = s * (1 + |v|) := by ring
  have h4 : s ^ (q - 2) * (s * v) ^ 2 = s ^ q * v ^ 2 := by
    rw [Real.rpow_sub hs, Real.rpow_two]
    field_simp
  rw [h1, h2, h3, mul_div_cancel_left₀ _ hs.ne', Real.mul_rpow hs.le (by linarith),
    Real.mul_rpow hs.le (by linarith), Real.mul_rpow hs.le (by positivity),
    mul_assoc (q * (q - 1) / 2), h4]
  have h := mul_le_mul_of_nonneg_left (abs_evenRemainder_le hq hv) (Real.rpow_nonneg hs.le q)
  rw [← abs_of_nonneg (Real.rpow_nonneg hs.le q), ← abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hs.le q)] at h
  refine le_of_eq_of_le (congrArg _ (by ring)) (h.trans_eq (by ring))

/-- The graph of `x ↦ x^r`, `r ≥ 1`, lies above its tangents on `[0, ∞)`. -/
private theorem rpow_tangent_le {r x y : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ r + r * x ^ (r - 1) * (y - x) ≤ y ^ r := by
  rcases hx.eq_or_lt with rfl | hx
  · rcases hr.eq_or_lt with rfl | hr
    · simp
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    simpa using Real.rpow_nonneg hy r
  have hs : -1 ≤ y / x - 1 := by linarith [div_nonneg hy hx.le]
  have h := mul_le_mul_of_nonneg_left (one_add_mul_self_le_rpow_one_add hs hr)
    (Real.rpow_nonneg hx.le r)
  rw [add_sub_cancel, Real.div_rpow hy hx.le,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx r).ne'] at h
  refine le_of_eq_of_le ?_ h
  rw [Real.rpow_sub_one hx.ne']
  field_simp

/-- Fourth-order expansion of `(|w + z|^p + |w - z|^p) / 2` at `w`, for `p = 2q ≥ 4`, in the
variables `a = |w|²`, `b = w · z`, `c = |z|²`. -/
theorem abs_even_rpow_sub_le_of_two_le {q a b c N : ℝ} (hq : 2 ≤ q) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : b ^ 2 ≤ a * c) (hN : a + c + 2 * |b| ≤ N) :
    |((a + c + 2 * b) ^ q + (a + c - 2 * b) ^ q) / 2 - a ^ q - q * a ^ (q - 1) * c
        - 2 * q * (q - 1) * a ^ (q - 2) * b ^ 2|
      ≤ 3000 * q ^ 4 * N ^ (q - 2) * c ^ 2 := by
  have hq1 : 1 ≤ q := by linarith
  have hN0 : 0 ≤ N := le_trans (by positivity) hN
  rcases hc.eq_or_lt with rfl | hc0
  · have hb0 : b = 0 := by
      rw [mul_zero] at hb
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hb (sq_nonneg b))
    simp [hb0]
  set s := a + c with hsdef
  have hs : 0 < s := add_pos_of_nonneg_of_pos ha hc0
  have hbs : |2 * b| ≤ s := by
    refine abs_le_of_sq_le_sq ?_ hs.le
    rw [hsdef]
    nlinarith [sq_nonneg (a - c)]
  have habs : |2 * b| = 2 * |b| := by rw [abs_mul, abs_two]
  have hsN : s ^ (q - 2) ≤ N ^ (q - 2) :=
    Real.rpow_le_rpow hs.le (by linarith [abs_nonneg b]) (by linarith)
  have hNq : 0 ≤ N ^ (q - 2) := Real.rpow_nonneg hN0 _
  have hq24 : q ^ 2 ≤ q ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
  have hq34 : q ^ 3 ≤ q ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
  -- the even part at `s`
  have T1 : |((s + 2 * b) ^ q + (s - 2 * b) ^ q) / 2 - s ^ q
        - q * (q - 1) / 2 * s ^ (q - 2) * (2 * b) ^ 2|
      ≤ 2560 * q ^ 4 * N ^ (q - 2) * c ^ 2 := by
    refine (abs_even_rpow_remainder_le (by linarith : 1 / 2 ≤ q) hs hbs).trans ?_
    rw [max_eq_right hq1]
    set t := s + |2 * b| with ht
    have ht0 : 0 < t := add_pos_of_pos_of_nonneg hs (abs_nonneg _)
    have htN : t ^ (q - 2) ≤ N ^ (q - 2) :=
      Real.rpow_le_rpow ht0.le (by rw [ht, habs]; exact hN) (by linarith)
    have htq : t ^ q = t ^ (q - 2) * t ^ 2 := by
      rw [Real.rpow_sub ht0, Real.rpow_two]
      field_simp
    have ht2 : t ^ 2 ≤ 4 * s ^ 2 := by
      have := pow_le_pow_left₀ ht0.le (show t ≤ 2 * s by linarith) 2
      linarith
    have hu4 : (2 * b / s) ^ 4 ≤ 16 * (c ^ 2 / s ^ 2) := by
      have hb4 : b ^ 4 ≤ s ^ 2 * c ^ 2 := by
        have h1 : b ^ 2 ≤ s * c := hb.trans (by gcongr; linarith)
        have := pow_le_pow_left₀ (sq_nonneg b) h1 2
        nlinarith
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right hb4 (sq_nonneg s)
      linear_combination 16 * this
    calc 40 * q ^ 4 * t ^ q * (2 * b / s) ^ 4
        ≤ 40 * q ^ 4 * (N ^ (q - 2) * (4 * s ^ 2)) * (16 * (c ^ 2 / s ^ 2)) := by
          rw [htq]
          gcongr
      _ = 2560 * q ^ 4 * N ^ (q - 2) * c ^ 2 := by
          field_simp
          ring
  -- the first-order expansion of `s^q`
  have T2 : |s ^ q - a ^ q - q * a ^ (q - 1) * c| ≤ q ^ 4 * N ^ (q - 2) * c ^ 2 := by
    have h1 := rpow_tangent_le hq1 ha hs.le
    have h2 := rpow_tangent_le hq1 hs.le ha
    have h3 := rpow_tangent_le (r := q - 1) (by linarith) hs.le ha
    have hsa : s - a = c := by rw [hsdef]; ring
    have has : a - s = -c := by rw [hsdef]; ring
    rw [hsa] at h1
    rw [has] at h2 h3
    rw [show q - 1 - 1 = q - 2 by ring] at h3
    have h4 : s ^ (q - 1) - a ^ (q - 1) ≤ (q - 1) * s ^ (q - 2) * c := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ q * c by positivity)
    have h6 : q * (q - 1) * s ^ (q - 2) * c ^ 2 ≤ q ^ 4 * N ^ (q - 2) * c ^ 2 := by
      have : q * (q - 1) ≤ q ^ 4 := le_trans (by nlinarith) hq24
      gcongr
    rw [abs_of_nonneg (by linarith)]
    linarith
  -- the coefficient of `b²`
  have T3 : |2 * q * (q - 1) * b ^ 2 * (s ^ (q - 2) - a ^ (q - 2))|
      ≤ 2 * q ^ 4 * N ^ (q - 2) * c ^ 2 := by
    have hd : 0 ≤ s ^ (q - 2) - a ^ (q - 2) :=
      sub_nonneg.2 (Real.rpow_le_rpow ha (by linarith) (by linarith))
    have h1 := rpow_tangent_le (r := q - 1) (by linarith) hs.le ha
    rw [show q - 1 - 1 = q - 2 by ring, show a - s = -c by rw [hsdef]; ring] at h1
    have hpow (x : ℝ) (hx : 0 ≤ x) : x ^ (q - 1) = x ^ (q - 2) * x := by
      rcases hq.eq_or_lt with rfl | hq'
      · norm_num
      rw [← Real.rpow_add_one' hx (by linarith)]
      congr 1
      ring
    rw [hpow s hs.le, hpow a ha] at h1
    have h2 : a * (s ^ (q - 2) - a ^ (q - 2)) ≤ (q - 2) * s ^ (q - 2) * c := by
      have : a = s - c := by rw [hsdef]; ring
      linear_combination h1 + s ^ (q - 2) * this
    have h3 : b ^ 2 * (s ^ (q - 2) - a ^ (q - 2)) ≤ q * N ^ (q - 2) * c ^ 2 := by
      calc b ^ 2 * (s ^ (q - 2) - a ^ (q - 2))
          ≤ a * c * (s ^ (q - 2) - a ^ (q - 2)) := mul_le_mul_of_nonneg_right hb hd
        _ = c * (a * (s ^ (q - 2) - a ^ (q - 2))) := by ring
        _ ≤ c * ((q - 2) * s ^ (q - 2) * c) := mul_le_mul_of_nonneg_left h2 hc
        _ = (q - 2) * s ^ (q - 2) * c ^ 2 := by ring
        _ ≤ q * N ^ (q - 2) * c ^ 2 := by gcongr; linarith
    have h0 : 0 ≤ q - 1 := by linarith
    rw [mul_assoc, abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg b) hd))]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * q * (q - 1) by positivity)
    have h5 : q * (q - 1) * q ≤ q ^ 4 :=
      le_trans (by nlinarith [mul_nonneg (show 0 ≤ q by linarith) (show 0 ≤ q by linarith)])
        hq34
    have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg hNq (sq_nonneg c))
    linarith
  have key : ((s + 2 * b) ^ q + (s - 2 * b) ^ q) / 2 - a ^ q - q * a ^ (q - 1) * c
        - 2 * q * (q - 1) * a ^ (q - 2) * b ^ 2
      = (((s + 2 * b) ^ q + (s - 2 * b) ^ q) / 2 - s ^ q
          - q * (q - 1) / 2 * s ^ (q - 2) * (2 * b) ^ 2)
        + (s ^ q - a ^ q - q * a ^ (q - 1) * c)
        + 2 * q * (q - 1) * b ^ 2 * (s ^ (q - 2) - a ^ (q - 2)) := by ring
  rw [key]
  refine (abs_add_three _ _ _).trans ?_
  have : 0 ≤ q ^ 4 * N ^ (q - 2) * c ^ 2 := by positivity
  linarith

/-- Fourth-order expansion of `(|ζ + y|^p + |ζ - y|^p) / 2` at a unit vector `ζ`, for
`1 ≤ p = 2q ≤ 4`, valid for all `y`; here `b = ζ · y` and `c = |y|²`. -/
theorem abs_even_rpow_sub_le_of_half_le {q b c : ℝ} (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ 2)
    (hb : b ^ 2 ≤ c) :
    |((1 + c + 2 * b) ^ q + (1 + c - 2 * b) ^ q) / 2 - 1 - q * c - 2 * q * (q - 1) * b ^ 2|
      ≤ 50000 * c ^ 2 := by
  have hc : 0 ≤ c := (sq_nonneg b).trans hb
  have hq0 : 0 ≤ q := by linarith
  set s := 1 + c with hsdef
  have hs1 : 1 ≤ s := by linarith
  have hs : 0 < s := by linarith
  have hbs : |2 * b| ≤ s := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (c - 1)]) hs.le
  have T1 : |((s + 2 * b) ^ q + (s - 2 * b) ^ q) / 2 - s ^ q
        - q * (q - 1) / 2 * s ^ (q - 2) * (2 * b) ^ 2| ≤ 40960 * c ^ 2 := by
    refine (abs_even_rpow_remainder_le hq1 hs hbs).trans ?_
    have htq : (s + |2 * b|) ^ q ≤ 4 * s ^ 2 := by
      refine (Real.rpow_le_rpow (by positivity) (show s + |2 * b| ≤ 2 * s by linarith)
        hq0).trans ?_
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hq2).trans_eq ?_
      rw [Real.rpow_two]
      ring
    have hq4 : (max 1 q) ^ 4 ≤ 16 :=
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le (by norm_num) hq2) 4).trans_eq
        (by norm_num)
    have hb4 : b ^ 4 ≤ c ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg b) hb 2
      linear_combination this
    have hu4 : (2 * b / s) ^ 4 ≤ 16 * c ^ 2 / s ^ 2 := by
      rw [div_pow]
      refine div_le_div₀ (by positivity) (by linear_combination 16 * hb4) (by positivity)
        (pow_le_pow_right₀ hs1 (by norm_num))
    calc 40 * (max 1 q) ^ 4 * (s + |2 * b|) ^ q * (2 * b / s) ^ 4
        ≤ 40 * 16 * (4 * s ^ 2) * (16 * c ^ 2 / s ^ 2) := by
          gcongr
      _ = 40960 * c ^ 2 := by
          field_simp
          ring
  have hqD (r t : ℝ) (ht : t ∈ Icc 0 c) :
      HasDerivAt (fun x : ℝ => (1 + x) ^ r) (r * (1 + t) ^ (r - 1)) t := by
    have ht' : 1 + t ≠ 0 := by linarith [ht.1]
    simpa using ((hasDerivAt_id t).const_add 1).rpow_const (p := r) (Or.inl ht')
  have hqprod : |q * (q - 1)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hq0]
    have h : |q - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    simpa only [mul_one] using mul_le_mul hq2 h (abs_nonneg _) zero_le_two
  have T2 : |s ^ q - 1 - q * c| ≤ 2 * c ^ 2 := by
    have hD := abs_le_mul_of_hasDerivAt (v := c) (B := 2)
      (f := fun t => q * (1 + t) ^ (q - 1) - q)
      (fun t ht => by
        refine (((hqD (q - 1) t ht).const_mul q).sub_const q).congr_deriv ?_
        rw [show q - 1 - 1 = q - 2 by ring])
      (by simp) (fun t ht => by
        rw [← mul_assoc, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith)) |>.trans hqprod)
    have h := abs_le_mul_of_hasDerivAt (f := fun t => (1 + t) ^ q - 1 - q * t)
      (fun t ht => ((hqD q t ht).sub_const 1).sub ((hasDerivAt_id t).const_mul q) |>.congr_deriv
        (by simp)) (by simp) hD c ⟨hc, le_rfl⟩
    exact h.trans_eq (show 2 * c * c = 2 * c ^ 2 by ring)
  have T3 : |2 * q * (q - 1) * b ^ 2 * (s ^ (q - 2) - 1)| ≤ 8 * c ^ 2 := by
    have hD := abs_le_mul_of_hasDerivAt (v := c) (B := 2)
      (f := fun t => (1 + t) ^ (q - 2) - 1)
      (fun t ht => (hqD (q - 2) t ht).sub_const 1)
      (by simp) (fun t ht => by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith))).trans
            (abs_le.2 ⟨by linarith, by linarith⟩))
    rw [abs_mul, show 2 * q * (q - 1) * b ^ 2 = 2 * (q * (q - 1)) * b ^ 2 by ring,
      abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg b)]
    calc 2 * |q * (q - 1)| * b ^ 2 * |s ^ (q - 2) - 1| ≤ 2 * 2 * c * (2 * c) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hqprod zero_le_two) (sq_nonneg _ ) |>.trans
              (mul_le_mul_of_nonneg_left hb (by norm_num))) (hD c ⟨hc, le_rfl⟩)
            (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have key : ((s + 2 * b) ^ q + (s - 2 * b) ^ q) / 2 - 1 - q * c - 2 * q * (q - 1) * b ^ 2
      = (((s + 2 * b) ^ q + (s - 2 * b) ^ q) / 2 - s ^ q
          - q * (q - 1) / 2 * s ^ (q - 2) * (2 * b) ^ 2)
        + (s ^ q - 1 - q * c) + 2 * q * (q - 1) * b ^ 2 * (s ^ (q - 2) - 1) := by ring
  rw [key]
  refine (abs_add_three _ _ _).trans ?_
  linarith [sq_nonneg c]

/-- Fourth-order expansion of `(|w + z|^p + |w - z|^p) / 2` at `w`, for `p = 2q ≥ 4`, in the
variables `a = |w|²`, `b = w · z`, `c = |z|²`. -/
theorem abs_even_rpow_sub_le_of_le_two {q b c : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (hb : b ^ 2 ≤ c) :
    |((1 + c + 2 * b) ^ q + (1 + c - 2 * b) ^ q) / 2 - 1 - q * c - 2 * q * (q - 1) * b ^ 2|
      ≤ 50000 * c ^ 2 := by
  exact abs_even_rpow_sub_le_of_half_le (by linarith) hq2 hb

/-- AZ, `e.fr.gen`: the second-order term at `w = ζ + y` against its value at `ζ` times
`|w|^p`, where `a = |w|²`, `β = ζ · z`, `δ = y · z`, `c = |z|²` and `r = |y|`. -/
theorem abs_secondOrder_sub_le {q a β δ c r : ℝ} (hq : 2 ≤ q) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (ham : a ≤ (1 + r) ^ 2) (ha1 : |1 - a| ≤ r * (2 + r)) (hβ : β ^ 2 ≤ c)
    (hδ : δ ^ 2 ≤ r ^ 2 * c) :
    |q * a ^ (q - 1) * c + 2 * q * (q - 1) * a ^ (q - 2) * (β + δ) ^ 2
        - (q * c + 2 * q * (q - 1) * β ^ 2) * a ^ q|
      ≤ 14 * q ^ 2 * c * r * ((1 + r) ^ 2) ^ (q - 2) * (1 + r) ^ 3 := by
  have hc : 0 ≤ c := (sq_nonneg β).trans hβ
  have hq0 : 0 ≤ q := by linarith
  have h1 : a ^ (q - 1) = a ^ (q - 2) * a := by
    rcases hq.eq_or_lt with rfl | hq'
    · norm_num
    rw [← Real.rpow_add_one' ha (by linarith)]
    congr 1
    ring
  have h2 : a ^ q = a ^ (q - 2) * a ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add' ha (by linarith), sub_add_cancel]
  have key : q * a ^ (q - 1) * c + 2 * q * (q - 1) * a ^ (q - 2) * (β + δ) ^ 2
        - (q * c + 2 * q * (q - 1) * β ^ 2) * a ^ q
      = a ^ (q - 2) * (q * c * (a * (1 - a))
          + 2 * q * (q - 1) * (δ * (2 * β + δ) + β ^ 2 * ((1 - a) * (1 + a)))) := by
    rw [h1, h2]
    ring
  rw [key, abs_mul, abs_of_nonneg (Real.rpow_nonneg ha _)]
  set m := 1 + r with hm
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hm3 : m ≤ m ^ 3 := le_self_pow₀ hm1 (by norm_num)
  have h1a : |1 - a| ≤ 2 * r * m := by
    refine ha1.trans ?_
    have := mul_le_mul_of_nonneg_left (show 2 + r ≤ 2 * m by linarith) hr
    linarith
  have E1 : |a * (1 - a)| ≤ 2 * r * m ^ 3 := by
    rw [abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul ham h1a (abs_nonneg _) (sq_nonneg m)).trans_eq (by ring)
  have E2 : |δ * (2 * β + δ)| ≤ 2 * r * c * m ^ 3 := by
    have hδβ : |δ * β| ≤ r * c := by
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg hr hc)
      have := mul_le_mul hδ hβ (sq_nonneg β) (mul_nonneg (sq_nonneg r) hc)
      linear_combination this
    have h3 : |δ * (2 * β + δ)| ≤ 2 * |δ * β| + δ ^ 2 := by
      rw [show δ * (2 * β + δ) = 2 * (δ * β) + δ ^ 2 by ring]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul 2, abs_two, abs_of_nonneg (sq_nonneg δ)]
    have h4 : 2 * (r * c) + r ^ 2 * c ≤ 2 * r * c * m := by
      have : 0 ≤ r ^ 2 * c := mul_nonneg (sq_nonneg r) hc
      rw [hm]
      linear_combination this
    have h5 := mul_le_mul_of_nonneg_left hm3 (show 0 ≤ 2 * r * c by positivity)
    linarith
  have E3 : |β ^ 2 * ((1 - a) * (1 + a))| ≤ 4 * r * c * m ^ 3 := by
    have h3 : 1 + a ≤ 2 * m ^ 2 := by linarith [one_le_pow₀ (n := 2) hm1]
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β),
      abs_of_nonneg (show 0 ≤ 1 + a by linarith)]
    exact (mul_le_mul hβ (mul_le_mul h1a h3 (by linarith) (by positivity))
      (mul_nonneg (abs_nonneg _) (by linarith)) hc).trans_eq (by ring)
  have E : |q * c * (a * (1 - a))
        + 2 * q * (q - 1) * (δ * (2 * β + δ) + β ^ 2 * ((1 - a) * (1 + a)))|
      ≤ 14 * q ^ 2 * c * r * m ^ 3 := by
    have h0 : 0 ≤ q - 1 := by linarith
    have hX : 0 ≤ r * c * m ^ 3 := by positivity
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (q * c), abs_mul (2 * q * (q - 1)), abs_of_nonneg (mul_nonneg hq0 hc),
      abs_of_nonneg (show 0 ≤ 2 * q * (q - 1) by positivity)]
    have F1 := mul_le_mul_of_nonneg_left E1 (mul_nonneg hq0 hc)
    have F2 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add E2 E3))
      (show 0 ≤ 2 * q * (q - 1) by positivity)
    have h3 : 2 * q + 12 * q * (q - 1) ≤ 14 * q ^ 2 := by nlinarith
    have F3 := mul_le_mul_of_nonneg_right h3 hX
    linarith
  have hpow : a ^ (q - 2) ≤ (m ^ 2) ^ (q - 2) := Real.rpow_le_rpow ha ham (by linarith)
  exact (mul_le_mul hpow E (abs_nonneg _) (Real.rpow_nonneg (sq_nonneg m) _)).trans_eq (by ring)

end AnomalousScaling.Fresh.Vector
