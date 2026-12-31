module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The choice of the parameters in the proof of Lemma 12.8 (`12-spectra.tex:141`, `12-spectra.tex:143`) -/

public section

namespace MatrixChaos.Spectra

/-- The coarse time `j = ⌊(1 - η) t⌋`. -/
theorem badCell_floor_bounds {η t : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (ht : 0 ≤ t) :
    (⌊(1 - η) * t⌋₊ : ℝ) ≤ t ∧ t - ⌊(1 - η) * t⌋₊ ≤ η * t + 1 := by
  have h1 := Nat.floor_le (mul_nonneg (sub_nonneg.2 hη1) ht)
  have h2 := Nat.lt_floor_add_one ((1 - η) * t)
  have h3 := mul_nonneg hη ht
  constructor <;> linarith

/-- The powers of the fine side `e^{j - t}`. -/
theorem badCell_side_rpow_le {j t u p : ℝ} (hp : 0 ≤ p) (h : t - j ≤ u) :
    (Real.exp j * Real.exp (-t)) ^ (-p) ≤ Real.exp (p * u) := by
  rw [← Real.exp_add, ← Real.exp_mul]
  exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left h hp])

/-- The decay of the fine term for `l = e^{a u}`, `u = η t`, with `a` large (`12-spectra.tex:141`). -/
theorem badCell_fine_decay {C Cp N D s : ℝ} (hC : 0 < C) (hCp : 0 < Cp) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hs : 1 < s) : ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 ≤ u →
      (C * Real.exp (D * (u + 1))) ^ (1 / s) *
        ((Real.exp ((Cp + (D + 1) / (1 - 1 / s)) * u))⁻¹ *
          (N + Cp * (1 + Real.exp (Cp * (u + 1))))) ^ (1 - 1 / s) ≤ K * Real.exp (-u) := by
  have hs0 : 0 < s := one_pos.trans hs
  have h1 : 0 < 1 - 1 / s := sub_pos.2 ((div_lt_one hs0).2 hs)
  set q := 1 - 1 / s
  let M := (N + 2 * Cp) * Real.exp Cp
  have hM : 0 < M := by positivity
  refine ⟨max 1 C * Real.exp D * M ^ q, by positivity, fun u hu => ?_⟩
  have hfirst : (C * Real.exp (D * (u + 1))) ^ (1 / s) ≤
      max 1 C * Real.exp D * Real.exp (D * u) := by
    have hx : C * Real.exp (D * (u + 1)) ≤ max 1 C * Real.exp (D * (u + 1)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    have hx1 : 1 ≤ max 1 C * Real.exp (D * (u + 1)) :=
      one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp (by positivity))
    calc
      _ ≤ (max 1 C * Real.exp (D * (u + 1))) ^ (1 / s) :=
        Real.rpow_le_rpow (by positivity) hx (by positivity)
      _ ≤ (max 1 C * Real.exp (D * (u + 1))) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 ((div_le_one hs0).2 hs.le)
      _ = _ := by rw [Real.rpow_one, mul_add, mul_one, Real.exp_add]; ring
  have hinner : N + Cp * (1 + Real.exp (Cp * (u + 1))) ≤ M * Real.exp (Cp * u) := by
    have he : 1 ≤ Real.exp (Cp * (u + 1)) := Real.one_le_exp (by positivity)
    have h2 : M * Real.exp (Cp * u) = (N + 2 * Cp) * Real.exp (Cp * (u + 1)) := by
      rw [mul_add, mul_one, Real.exp_add]
      ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left he hN
    have h4 := mul_le_mul_of_nonneg_left he hCp.le
    linarith
  have hsecond : ((Real.exp ((Cp + (D + 1) / q) * u))⁻¹ *
      (N + Cp * (1 + Real.exp (Cp * (u + 1))))) ^ q ≤ M ^ q * Real.exp (-((D + 1) * u)) := by
    calc
      _ ≤ ((Real.exp ((Cp + (D + 1) / q) * u))⁻¹ * (M * Real.exp (Cp * u))) ^ q :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hinner (by positivity)) h1.le
      _ = (M * Real.exp (-((D + 1) / q * u))) ^ q := by
        congr 1
        rw [← Real.exp_neg, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ = _ := by
        rw [Real.mul_rpow hM.le (Real.exp_nonneg _), ← Real.exp_mul]
        congr 2
        field_simp
  calc
    _ ≤ (max 1 C * Real.exp D * Real.exp (D * u)) * (M ^ q * Real.exp (-((D + 1) * u))) :=
      mul_le_mul hfirst hsecond (by positivity) (by positivity)
    _ = max 1 C * Real.exp D * M ^ q * (Real.exp (D * u) * Real.exp (-((D + 1) * u))) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

/-- A polynomial factor is absorbed by the exponential. -/
theorem badCell_poly_decay {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (t + 1) * Real.exp (-(c * t)) ≤ (2 / c + 1) * Real.exp (-(c / 2 * t)) := by
  have h2 : t + 1 ≤ (2 / c + 1) * Real.exp (c / 2 * t) := by
    have h3 : 2 / c * (c / 2 * t) = t := by field_simp
    have h4 := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (c / 2 * t)))
      (by positivity : 0 ≤ 2 / c)
    have h5 : 1 ≤ Real.exp (c / 2 * t) := Real.one_le_exp (by positivity)
    linarith
  calc
    _ ≤ (2 / c + 1) * Real.exp (c / 2 * t) * Real.exp (-(c * t)) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The range of the logarithms of the masses (`12-spectra.tex:143`): the errors of the coarse and
of the fine bands and the constants are at most `δ t`. Here `b = 2 z_1 - B`, so that `α_θ = d - b`. -/
theorem badCell_range {D b M a η ε Cd δ N j t : ℝ} (hN : 0 < N) (hb : |b| ≤ M)
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (hCd : 0 ≤ Cd) (hη' : (M + a) * η ≤ δ / 4)
    (hε' : (2 + 2 * Cd) * ε ≤ δ / 4) (hjt : j ≤ t) (hj : t - j ≤ η * t + 1)
    (ht : 0 ≤ t) (hlarge : M + 2 + |Real.log N| ≤ δ / 2 * t) :
    Real.exp (-t) ^ (D - b + δ) ≤ Real.exp (j * b - (2 * (ε * t) + 2)) *
      ((Real.exp (a * (η * t)))⁻¹ * Real.exp (-(D * t))) ∧
    N * (Real.exp (j * b + (2 * (ε * t) + 2 + 2 * (Cd * ε * t))) *
      (Real.exp (a * (η * t)) * Real.exp (-(D * t)))) ≤ Real.exp (-t) ^ (D - b - δ) := by
  have hM : 0 ≤ M := (abs_nonneg b).trans hb
  have h1 : |(t - j) * b| ≤ (η * t + 1) * M := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hjt)]
    exact mul_le_mul hj hb (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hη' ht
  have h3 := mul_le_mul_of_nonneg_right hε' ht
  have h4 := abs_le.1 h1
  have h5 := le_abs_self (Real.log N)
  have h6 := abs_nonneg (Real.log N)
  have h7 : 0 ≤ Cd * ε * t := by positivity
  constructor
  · rw [← Real.exp_neg, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [h4.2])
  · rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    nth_rw 1 [← Real.exp_log hN]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [h4.1])

end MatrixChaos.Spectra
