module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Proposition 5.4(b), Step 2: the real inequalities behind `‖Z‖_{L^q} ≤ C`

Three elementary bounds: `x^r ≤ (r/(2c))^{r/2} e^{c x²}`, the `r`th power of a sum of three terms, and of the
Euclidean norm of finitely many terms; and their combination for the decomposition `Z ≤ 1 + C (1 + ℰ + w)³`.
-/

public section

namespace QuenchedIntermittency.Moments

/-- `x^r ≤ (r/(2c))^{r/2} exp(c x²)` for `x ≥ 0`, `r, c > 0`. -/
theorem qiresample_rpow_le_exp {c x r : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hr : 0 < r) :
    x ^ r ≤ (r / (2 * c)) ^ (r / 2) * Real.exp (c * x ^ 2) := by
  set s := r / 2 with hs
  have hs0 : 0 < s := by positivity
  set t := c * x ^ 2 / s with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 : t ^ s ≤ Real.exp (c * x ^ 2) := by
    calc t ^ s ≤ Real.exp (t - 1) ^ s :=
          Real.rpow_le_rpow ht0 (by linarith [Real.add_one_le_exp (t - 1)]) hs0.le
      _ = Real.exp (s * (t - 1)) := by rw [← Real.exp_mul, mul_comm]
      _ ≤ Real.exp (c * x ^ 2) := Real.exp_le_exp.2 (by
          have : s * t = c * x ^ 2 := by rw [ht]; field_simp
          nlinarith [hs0])
  have h2 : x ^ r = (s / c) ^ s * t ^ s := by
    rw [← Real.mul_rpow (by positivity) ht0, show s / c * t = x ^ 2 by rw [ht]; field_simp,
      ← Real.rpow_two, ← Real.rpow_mul hx, show 2 * s = r by rw [hs]; ring]
  rw [h2, show r / (2 * c) = s / c by rw [hs]; field_simp]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `(a + b + c)^r ≤ 3^r (a^r + b^r + c^r)` for nonnegative `a, b, c` and `r ≥ 0`. -/
theorem qiresample_add3_rpow_le {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (a + b + c) ^ r ≤ 3 ^ r * (a ^ r + b ^ r + c ^ r) := by
  have ha' := Real.rpow_nonneg ha r
  have hb' := Real.rpow_nonneg hb r
  have hc' := Real.rpow_nonneg hc r
  have key : ∀ u : ℝ, 0 ≤ u → a + b + c ≤ 3 * u → u ^ r ≤ a ^ r + b ^ r + c ^ r →
      (a + b + c) ^ r ≤ 3 ^ r * (a ^ r + b ^ r + c ^ r) := fun u hu h1 h2 ↦
    calc (a + b + c) ^ r ≤ (3 * u) ^ r := Real.rpow_le_rpow (by positivity) h1 hr
      _ = 3 ^ r * u ^ r := Real.mul_rpow (by norm_num) hu
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  all_goals first
    | exact key c hc (by linarith) (by linarith)
    | exact key b hb (by linarith) (by linarith)
    | exact key a ha (by linarith) (by linarith)

/-- `(∑_j e_j²)^{r/2} ≤ n^r ∑_j e_j^r` for nonnegative `e_j`, `j < n`, and `r ≥ 1`. -/
theorem qiresample_sqrt_sum_sq_rpow_le {n : ℕ} (e : Fin n → ℝ) (he : ∀ j, 0 ≤ e j) {r : ℝ} (hr : 1 ≤ r) :
    Real.sqrt (∑ j, e j ^ 2) ^ r ≤ (n : ℝ) ^ r * ∑ j, e j ^ r := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Real.zero_rpow (zero_lt_one.trans_le hr).ne']
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h1 : Real.sqrt (∑ j, e j ^ 2) ≤ ∑ j, e j := by
    rw [Real.sqrt_le_left (Finset.sum_nonneg fun j _ ↦ he j)]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ he j
  have h2 := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin n)) e hr
  simp only [abs_of_nonneg (he _), Finset.card_univ, Fintype.card_fin] at h2
  calc Real.sqrt (∑ j, e j ^ 2) ^ r ≤ (∑ j, e j) ^ r :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) h1 (zero_le_one.trans hr)
    _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (Finset.sum_nonneg fun j _ ↦
          Real.rpow_nonneg (he j) r))

/-- The combination: from `Z ≤ 1 + C W³`, `W = 1 + E + w`, and `E^{3q} ≤ S`, we get
`Z^q ≤ (1 + C)^q 3^{3q} (1 + S + w^{3q})`. -/
theorem qiresample_pointwise {Z E w S C q : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ 1 + C * (1 + E + w) ^ 3) (hE : 0 ≤ E) (hw : 0 ≤ w) (hS : E ^ (3 * q) ≤ S) :
    Z ^ q ≤ (1 + C) ^ q * 3 ^ (3 * q) * (1 + S + w ^ (3 * q)) := by
  have hW : 1 ≤ 1 + E + w := by linarith
  have h1 : Z ≤ (1 + C) * (1 + E + w) ^ 3 := by
    have := one_le_pow₀ (n := 3) hW
    nlinarith
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  calc Z ^ q ≤ ((1 + C) * (1 + E + w) ^ 3) ^ q := Real.rpow_le_rpow hZ0 h1 hq0
    _ = (1 + C) ^ q * (1 + E + w) ^ (3 * q) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num [mul_comm]
    _ ≤ (1 + C) ^ q * (3 ^ (3 * q) * (1 ^ (3 * q) + E ^ (3 * q) + w ^ (3 * q))) :=
        mul_le_mul_of_nonneg_left (qiresample_add3_rpow_le zero_le_one hE hw (by positivity)) (by positivity)
    _ ≤ _ := by
        rw [Real.one_rpow]
        have := Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (3 * q)
        have := Real.rpow_nonneg (show (0 : ℝ) ≤ 1 + C by linarith) q
        nlinarith [mul_nonneg ‹0 ≤ (1 + C) ^ q› ‹0 ≤ (3 : ℝ) ^ (3 * q)›]

/-- The constants of `‖Z‖_{L^q} ≤ C`: with `A = (1 + C)^q 3^{3q}`, the sum of the three terms is at most `B^q`. -/
theorem qiresample_const_le {C c K n q : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1) (hK : 1 ≤ K)
    (hn : 1 ≤ n) (hq : 1 ≤ q) :
    (1 + C) ^ q * 3 ^ (3 * q) + (1 + C) ^ q * 3 ^ (3 * q) * n ^ (3 * q) * (n * (32 * K) ^ (3 * q)) +
      (1 + C) ^ q * 3 ^ (3 * q) * (1 / c) ^ (3 * q) * 2 ≤
    (4 * ((1 + C) * 27) * n ^ 4 * (32 * K / c) ^ 3) ^ q := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hD : 1 ≤ 32 * K / c := by
    rw [le_div_iff₀ hc]; linarith
  have h3 : ∀ {x : ℝ}, 0 ≤ x → x ^ (3 * q) = (x ^ 3) ^ q := fun hx ↦ by
    rw [Real.rpow_mul hx]; norm_cast
  have h4' : n ^ (4 * q) = (n ^ 4) ^ q := by rw [Real.rpow_mul hn0.le]; norm_cast
  have hA : (1 + C) ^ q * 3 ^ (3 * q) = ((1 + C) * 27) ^ q := by
    rw [Real.mul_rpow (by linarith) (by norm_num), h3 (by norm_num)]; norm_num
  set Y := (n ^ 4 * (32 * K / c) ^ 3) ^ q with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn)
    (one_le_pow₀ hD)) hq0
  have hDq : (32 * K / c) ^ 3 ≥ 1 := one_le_pow₀ hD
  have hY2 : n ^ (3 * q) * (n * (32 * K) ^ (3 * q)) ≤ Y := by
    have e1 : n ^ (3 * q) * n ≤ (n ^ 4) ^ q := by
      calc n ^ (3 * q) * n ≤ n ^ (3 * q) * n ^ q :=
            mul_le_mul_of_nonneg_left (by simpa using Real.rpow_le_rpow_of_exponent_le hn hq) (by positivity)
        _ = n ^ (4 * q) := by rw [← Real.rpow_add hn0]; ring_nf
        _ = _ := h4'
    have e2 : (32 * K) ^ (3 * q) ≤ ((32 * K / c) ^ 3) ^ q := by
      rw [← h3 (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (le_div_self (by positivity) hc hc1) (by positivity)
    calc n ^ (3 * q) * (n * (32 * K) ^ (3 * q)) = (n ^ (3 * q) * n) * (32 * K) ^ (3 * q) := by ring
      _ ≤ (n ^ 4) ^ q * ((32 * K / c) ^ 3) ^ q :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = Y := by rw [hY, Real.mul_rpow (by positivity) (by positivity)]
  have hY3 : (1 / c) ^ (3 * q) ≤ Y := by
    have : (1 / c) ^ (3 * q) ≤ ((32 * K / c) ^ 3) ^ q := by
      rw [← h3 (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by
        rw [div_le_div_iff_of_pos_right hc]; linarith) (by positivity)
    refine this.trans ?_
    rw [hY, Real.mul_rpow (by positivity) (by positivity)]
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (one_le_pow₀ hn) hq0)
  have h4 : (4 : ℝ) ≤ 4 ^ q := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hq
  have ha : 0 ≤ ((1 + C) * 27) ^ q := Real.rpow_nonneg (by positivity) q
  have hR : (4 * ((1 + C) * 27) * n ^ 4 * (32 * K / c) ^ 3) ^ q = 4 ^ q * (((1 + C) * 27) ^ q * Y) := by
    rw [show 4 * ((1 + C) * 27) * n ^ 4 * (32 * K / c) ^ 3 = 4 * (((1 + C) * 27) * (n ^ 4 * (32 * K / c) ^ 3))
      by ring, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  have hL : (1 + C) ^ q * 3 ^ (3 * q) + (1 + C) ^ q * 3 ^ (3 * q) * n ^ (3 * q) * (n * (32 * K) ^ (3 * q)) +
      (1 + C) ^ q * 3 ^ (3 * q) * (1 / c) ^ (3 * q) * 2 = ((1 + C) * 27) ^ q *
        (1 + n ^ (3 * q) * (n * (32 * K) ^ (3 * q)) + (1 / c) ^ (3 * q) * 2) := by rw [hA]; ring
  rw [hR, hL]
  have hs : 1 + n ^ (3 * q) * (n * (32 * K) ^ (3 * q)) + (1 / c) ^ (3 * q) * 2 ≤ 4 * Y := by linarith
  calc _ ≤ ((1 + C) * 27) ^ q * (4 * Y) := mul_le_mul_of_nonneg_left hs ha
    _ ≤ _ := by nlinarith [mul_nonneg ha (zero_le_one.trans hY1)]

end QuenchedIntermittency.Moments
