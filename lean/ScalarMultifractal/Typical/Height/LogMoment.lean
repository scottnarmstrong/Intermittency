module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Genealogy.Descent.Average
import ScalarMultifractal.Typical.Height.Trace

/-! # The energy-weighted logarithm (Proposition 10.8, Step 7)

Source: `sections/10b-heights.tex:79-83`. If the moments of a cell average satisfy `E Y^q ≤ exp (c q (q - 1) H + C (1 + H/h))` for
`3/4 ≤ q ≤ 5/4` and `E Y ≥ exp (-C (1 + H/h))`, then `E [Y |log Y - c H|] ≤ C' (1 + √H + H/√h) E Y`. For every `T`,
`s |L| ≤ T + e^{-T} (e^{s L} + e^{-s L})`, which is integrated against `Y` and optimized in `T` and `s`. -/

public section

open MeasureTheory AnomalousScaling
open scoped ENNReal

namespace ScalarMultifractal.Typical.Height

variable {d : ℕ}

/-- The pointwise exponential bound for `x |log x - a|`. -/
private theorem mul_abs_log_le {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (hs1 : s < 1) (a T : ℝ) :
    s * (x * |Real.log x - a|) ≤
      T * x + Real.exp (-T) * (Real.exp (-(s * a)) * x ^ (1 + s) + Real.exp (s * a) * x ^ (1 - s)) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_mul, mul_zero, mul_zero, zero_add]
    positivity
  have h1 : s * |Real.log x - a| ≤ T + Real.exp (-T) * Real.exp (s * |Real.log x - a|) := by
    rw [← Real.exp_add]
    linarith [Real.add_one_le_exp (-T + s * |Real.log x - a|)]
  have h2 : Real.exp (s * |Real.log x - a|) ≤ Real.exp (s * (Real.log x - a)) + Real.exp (-(s * (Real.log x - a))) := by
    rcases abs_cases (Real.log x - a) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith [Real.exp_pos (-(s * (Real.log x - a)))]
    · rw [mul_neg]
      linarith [Real.exp_pos (s * (Real.log x - a))]
  have e1 : Real.exp (-(s * a)) * x ^ (1 + s) = x * Real.exp (s * (Real.log x - a)) := by
    rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_def_of_pos hx, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have e2 : Real.exp (s * a) * x ^ (1 - s) = x * Real.exp (-(s * (Real.log x - a))) := by
    rw [Real.rpow_sub hx, Real.rpow_one, Real.rpow_def_of_pos hx, div_eq_mul_inv, ← Real.exp_neg, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [e1, e2, ← mul_add]
  calc s * (x * |Real.log x - a|) = x * (s * |Real.log x - a|) := by ring
    _ ≤ x * (T + Real.exp (-T) * (Real.exp (s * (Real.log x - a)) + Real.exp (-(s * (Real.log x - a))))) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hx.le
      gcongr
    _ = _ := by ring

/-- `((1 + H/h)(1 + H))^{1/2} ≤ 1 + √H + H/√h` and `1 + H/h ≤ 1 + √H + H/√h`, for `h ≥ 1`. -/
private theorem scale_bounds {H h : ℝ} (hH : 0 ≤ H) (hh : 1 ≤ h) :
    Real.sqrt ((1 + H / h) * (1 + H)) ≤ 1 + Real.sqrt H + H / Real.sqrt h ∧
      1 + H / h ≤ 1 + Real.sqrt H + H / Real.sqrt h := by
  have hr : 1 ≤ Real.sqrt h := Real.one_le_sqrt.2 hh
  have hr2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt (by linarith)
  have hu := Real.sqrt_nonneg H
  have hu2 : Real.sqrt H ^ 2 = H := Real.sq_sqrt hH
  have h1 : H / h ≤ H / Real.sqrt h := by
    refine div_le_div_of_nonneg_left hH (by linarith) ?_
    nlinarith
  have h0 : 0 ≤ H / Real.sqrt h := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩, by linarith⟩
  have h2 : H / h * H = (H / Real.sqrt h) ^ 2 := by rw [div_pow, hr2]; ring
  nlinarith [mul_nonneg hu h0]

/-- The choice of the tilt `s`. -/
private theorem exists_tilt {H h C : ℝ} (hH : 0 ≤ H) (hh : 1 ≤ h) (hC : 0 ≤ C) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 4 ∧
      s ^ 2 * H + 2 * (C * (1 + H / h)) + 2 ≤ s * ((8 * C + 12) * (1 + Real.sqrt H + H / Real.sqrt h)) := by
  obtain ⟨h1, h2⟩ := scale_bounds hH hh
  set X := 1 + H / h with hX
  set Z := 1 + Real.sqrt H + H / Real.sqrt h
  have hX1 : 1 ≤ X := by rw [hX]; linarith [show 0 ≤ H / h by positivity]
  have hCX : 0 ≤ C * X := by positivity
  rcases le_or_gt (1 + H) (16 * X) with hc | hc
  · refine ⟨1 / 4, by norm_num, le_rfl, ?_⟩
    have : (8 * C + 12) * X ≤ (8 * C + 12) * Z := mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  · set t := Real.sqrt (X / (1 + H)) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
    have ht2 : t ^ 2 = X / (1 + H) := Real.sq_sqrt (by positivity)
    have ht3 : t ^ 2 * (1 + H) = X := by rw [ht2]; field_simp
    have ht4 : t ≤ 1 / 4 := by
      rw [ht, Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]
      linarith
    have ht5 : t * Real.sqrt (X * (1 + H)) = X := by
      rw [ht, ← Real.sqrt_mul (by positivity), show X / (1 + H) * (X * (1 + H)) = X ^ 2 by field_simp]
      exact Real.sqrt_sq (by linarith)
    refine ⟨t, ht0, ht4, ?_⟩
    have h3 : (8 * C + 12) * X ≤ t * ((8 * C + 12) * Z) := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (8 * C + 12) * t by positivity)
      calc (8 * C + 12) * X = (8 * C + 12) * t * Real.sqrt (X * (1 + H)) := by rw [mul_assoc, ht5]
        _ ≤ _ := this
        _ = _ := by ring
    nlinarith [sq_nonneg t]

/-- **From the moments to the weighted logarithm**, in cell-average form. -/
theorem lintegral_cellAvg_mul_abs_log_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {I : Set (Fin d → ℤ)}
    (hI : I.Finite) {f : I → Ω → ℝ} (hf : ∀ y, Measurable (f y)) (h0 : ∀ᵐ ω ∂P, ∀ y, 0 ≤ f y ω) {c C H h : ℝ}
    (hc : c ≤ 1) (hC : 0 ≤ C) (hH : 0 ≤ H) (hh : 1 ≤ h)
    (hm : ∀ q : ℝ, 3 / 4 ≤ q → q ≤ 5 / 4 → (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω ^ q) ∂P) ∈
      Set.Icc (ENNReal.ofReal (Real.exp (c * (q * (q - 1)) * H - C * (1 + H / h))))
        (ENNReal.ofReal (Real.exp (c * (q * (q - 1)) * H + C * (1 + H / h))))) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω * |Real.log (f y ω) - c * H|) ∂P ≤
      ENNReal.ofReal ((8 * C + 12) * (1 + Real.sqrt H + H / Real.sqrt h)) *
        ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω) ∂P := by
  obtain ⟨s, hs, hs4, hopt⟩ := exists_tilt hH hh hC
  have hfin := hI.fintype
  set X := C * (1 + H / h) with hX
  have hX0 : 0 ≤ X := by positivity
  set T := s ^ 2 * H + 2 * X with hTdef
  have hT : 0 ≤ T := by positivity
  set m : ℝ → ℝ≥0∞ := fun q ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω ^ q) ∂P with hmdef
  have hm1 : ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω) ∂P = m 1 := by simp only [hmdef, Real.rpow_one]
  have havg0 (q : ℝ) : ∀ᵐ ω ∂P, 0 ≤ cellAvg I fun y ↦ f y ω ^ q := h0.mono fun ω hω ↦ by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact div_nonneg (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hω y) _) (Nat.cast_nonneg _)
  have hmeas (q : ℝ) : Measurable fun ω ↦ ENNReal.ofReal (cellAvg I fun y ↦ f y ω ^ q) :=
    (measurable_cellAvg hI fun y ↦ (hf y).pow_const q).ennreal_ofReal
  -- the integrated pointwise bound
  have h1 : ENNReal.ofReal s * ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω * |Real.log (f y ω) - c * H|) ∂P ≤
      ENNReal.ofReal T * m 1 + (ENNReal.ofReal (Real.exp (-T) * Real.exp (-(s * (c * H)))) * m (1 + s) +
        ENNReal.ofReal (Real.exp (-T) * Real.exp (s * (c * H))) * m (1 - s)) := by
    simp only [hmdef]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left ((hmeas _).const_mul _), ← lintegral_add_left ((hmeas _).const_mul _)]
    refine lintegral_mono_ae ?_
    filter_upwards [h0, havg0 1, havg0 (1 + s), havg0 (1 - s)] with ω hω a1 a2 a3
    rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul hT, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [cellAvg, finsum_eq_sum_of_fintype, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
    refine (mul_abs_log_le (hω y) hs (by linarith) (c * H) T).trans_eq ?_
    rw [Real.rpow_one]
    ring
  -- the two exponential moments
  have h2 : 1 ≤ ENNReal.ofReal (Real.exp X) * m 1 := by
    have := (hm 1 (by norm_num) (by norm_num)).1
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp X) *
          ENNReal.ofReal (Real.exp (c * ((1 : ℝ) * (1 - 1)) * H - C * (1 + H / h))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← hX, ← ENNReal.ofReal_one, ← Real.exp_zero]
          congr 2
          ring
      _ ≤ _ := mul_le_mul' le_rfl this
  have h3 {a q : ℝ} (hq : 3 / 4 ≤ q) (hq' : q ≤ 5 / 4) (ha : a + c * (q * (q - 1)) * H ≤ s ^ 2 * H) :
      ENNReal.ofReal (Real.exp (-T) * Real.exp a) * m q ≤ m 1 := by
    calc _ ≤ ENNReal.ofReal (Real.exp (-T) * Real.exp a) *
            ENNReal.ofReal (Real.exp (c * (q * (q - 1)) * H + X)) * 1 := by
          rw [mul_one]; exact mul_le_mul' le_rfl (hm q hq hq').2
      _ ≤ ENNReal.ofReal (Real.exp (-T) * Real.exp a) * ENNReal.ofReal (Real.exp (c * (q * (q - 1)) * H + X)) *
            (ENNReal.ofReal (Real.exp X) * m 1) := mul_le_mul' le_rfl h2
      _ = ENNReal.ofReal (Real.exp (-T + a + (c * (q * (q - 1)) * H + X) + X)) * m 1 := by
          rw [← mul_assoc, ← Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      _ ≤ 1 * m 1 := by
          refine mul_le_mul' ?_ le_rfl
          exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith))
      _ = _ := one_mul _
  have hcs : c * (s ^ 2 * H) ≤ s ^ 2 * H := mul_le_of_le_one_left (by positivity) hc
  have h4 : ENNReal.ofReal s * ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω * |Real.log (f y ω) - c * H|) ∂P ≤
      ENNReal.ofReal (T + 2) * m 1 := by
    have e1 : -(s * (c * H)) + c * ((1 + s) * (1 + s - 1)) * H = c * (s ^ 2 * H) := by ring
    have e2 : s * (c * H) + c * ((1 - s) * (1 - s - 1)) * H = c * (s ^ 2 * H) := by ring
    refine h1.trans ((add_le_add le_rfl (add_le_add (h3 (by linarith) (by linarith) (e1.trans_le hcs))
      (h3 (by linarith) (by linarith) (e2.trans_le hcs)))).trans_eq ?_)
    rw [ENNReal.ofReal_add hT zero_le_two, add_mul, ENNReal.ofReal_ofNat, two_mul]
  rw [hm1]
  have h5 := h4.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hopt) le_rfl)
  rw [ENNReal.ofReal_mul hs.le, mul_assoc] at h5
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top).1 h5

end ScalarMultifractal.Typical.Height
