module

public import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliStandardScalar
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The constant of the Caccioppoli inequality with boundary

The proof of ABK26 Proposition 2.9 in CoarseGraining gives, on a cube of scale zero, an explicit
constant which depends on `s` and `t`. This file bounds its power `2 + 4s/(1-s-t)`, times the factor
`s^{-2s/(1-s-t)}` of the statement in CoarseGraining, by `(C/(1-s-t))^{2 + 4s/(1-s-t)}`, for all
`s, t > 0` with `s + t < 1`.

Write `σ = 1 - s - t` and `a = s/σ`. The iteration over the radii costs `(C(1 + a))^{2 + 2a}`, and
the coefficients cost `(s²(1 - s))^{-2a}`. Since `(1 + a)^{2 + 2a} a^{-4a} ≤ C^{2 + 4a}`, the
product is at most `(C/σ)^{2 + 4a}`.
-/

public section

open Homogenization Homogenization.Book.Ch03

namespace AnomalousScaling

private theorem exp_le_three_rpow {x : ℝ} (hx : 0 ≤ x) : Real.exp x ≤ 3 ^ x := by
  rw [← Real.exp_one_rpow]
  exact Real.rpow_le_rpow (Real.exp_pos 1).le Real.exp_one_lt_three.le hx

private theorem one_add_rpow_mul_rpow_neg_le {a : ℝ} (ha : 0 < a) :
    (1 + a) ^ (2 + 2 * a) * a ^ (-(4 * a)) ≤ 9 ^ (2 + 4 * a) := by
  have h1 : 0 < 1 + a := by linarith
  have hlog : ∀ {x : ℝ}, 0 < x → Real.log x ≤ x - 1 := fun hx ↦ Real.log_le_sub_one_of_pos hx
  have hA : (1 + a) * Real.log (1 + a) - 2 * (a * Real.log a) ≤ 2 + a := by
    have e1 : Real.log (1 + a) ≤ a := by linarith [hlog h1]
    have e2 : a * Real.log (1 + a) - a * Real.log a ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (hlog (div_pos h1 ha)) ha.le
      rw [Real.log_div h1.ne' ha.ne', mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne'] at h
      linarith
    have e3 : -(a * Real.log a) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ha) ha.le
      rw [mul_sub, mul_inv_cancel₀ ha.ne'] at h
      linarith
    linarith
  calc (1 + a) ^ (2 + 2 * a) * a ^ (-(4 * a))
      = Real.exp (2 * ((1 + a) * Real.log (1 + a) - 2 * (a * Real.log a))) := by
        rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos ha, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (2 * (2 + 4 * a)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 3 ^ (2 * (2 + 4 * a)) := exp_le_three_rpow (by linarith)
    _ = 9 ^ (2 + 4 * a) := by
        rw [Real.rpow_mul (by norm_num)]
        norm_num

/-- The scalar inequality behind the exponent `2 + 4s/σ`. -/
private theorem core_scalar_le {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) (hsσ : s + σ < 1) :
    (12 * (1 + s / σ)) ^ (2 + 2 * (s / σ)) * (s ^ (-(4 * (s / σ))) * (1 - s) ^ (-(2 * (s / σ)))) ≤
      (216 / σ) ^ (2 + 4 * (s / σ)) := by
  set a := s / σ with ha
  have ha0 : 0 < a := div_pos hs hσ
  have hsa : s = a * σ := (div_mul_cancel₀ s hσ.ne').symm
  have h1s : 0 < 1 - s := by linarith
  have hσ1 : 1 ≤ 1 / σ := (one_le_div hσ).2 (by linarith)
  have hneg : ∀ {x y e : ℝ}, 0 < x → x ≤ y → 0 ≤ e → y ^ (-e) ≤ x ^ (-e) := fun hx hxy he ↦
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
  have hinv : ∀ {x e : ℝ}, 0 < x → x ^ (-e) = (1 / x) ^ e := fun hx ↦ by
    rw [one_div, Real.inv_rpow hx.le, Real.rpow_neg hx.le]
  have hup : ∀ {c e e' : ℝ}, 1 ≤ c → e ≤ e' → c ^ e ≤ c ^ e' := fun hc he ↦
    Real.rpow_le_rpow_of_exponent_le hc he
  rcases le_total s (1 / 2) with hs2 | hs2
  · have e1 : (1 - s) ^ (-(2 * a)) ≤ 2 ^ (2 * a) := by
      refine (hneg (x := 1 / 2) (by norm_num) (by linarith) (by linarith)).trans (le_of_eq ?_)
      rw [hinv (by norm_num)]
      norm_num
    have e2 : s ^ (-(4 * a)) = a ^ (-(4 * a)) * (1 / σ) ^ (4 * a) := by
      conv_lhs => rw [hsa]
      rw [Real.mul_rpow ha0.le hσ.le, hinv hσ]
    calc (12 * (1 + a)) ^ (2 + 2 * a) * (s ^ (-(4 * a)) * (1 - s) ^ (-(2 * a)))
        ≤ (12 * (1 + a)) ^ (2 + 2 * a) * (s ^ (-(4 * a)) * 2 ^ (2 * a)) := by gcongr
      _ = 12 ^ (2 + 2 * a) * ((1 + a) ^ (2 + 2 * a) * a ^ (-(4 * a))) *
            ((1 / σ) ^ (4 * a) * 2 ^ (2 * a)) := by
          rw [e2, Real.mul_rpow (by norm_num) (by linarith)]
          ring
      _ ≤ 12 ^ (2 + 4 * a) * 9 ^ (2 + 4 * a) * ((1 / σ) ^ (2 + 4 * a) * 2 ^ (2 + 4 * a)) := by
          gcongr ?_ * ?_ * (?_ * ?_)
          · exact hup (by norm_num) (by linarith)
          · exact one_add_rpow_mul_rpow_neg_le ha0
          · exact hup hσ1 (by linarith)
          · exact hup (by norm_num) (by linarith)
      _ = (216 / σ) ^ (2 + 4 * a) := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num),
            ← Real.mul_rpow (by positivity) (by norm_num),
            ← Real.mul_rpow (by norm_num) (by positivity)]
          congr 1
          ring
  · have e1 : (1 - s) ^ (-(2 * a)) ≤ (1 / σ) ^ (2 * a) := by
      rw [← hinv hσ]
      exact hneg hσ (by linarith) (by linarith)
    have e2 : s ^ (-(4 * a)) ≤ 2 ^ (4 * a) := by
      refine (hneg (x := 1 / 2) (by norm_num) hs2 (by linarith)).trans (le_of_eq ?_)
      rw [hinv (by norm_num)]
      norm_num
    have e3 : 1 + a ≤ 1 / σ := by
      rw [ha, show 1 + s / σ = (σ + s) / σ by field_simp]
      gcongr
      linarith
    calc (12 * (1 + a)) ^ (2 + 2 * a) * (s ^ (-(4 * a)) * (1 - s) ^ (-(2 * a)))
        ≤ (12 * (1 / σ)) ^ (2 + 2 * a) * (2 ^ (4 * a) * (1 / σ) ^ (2 * a)) := by gcongr
      _ = 12 ^ (2 + 2 * a) * 2 ^ (4 * a) * (1 / σ) ^ (2 + 4 * a) := by
          have h : (1 / σ) ^ (2 + 4 * a) = (1 / σ) ^ (2 + 2 * a) * (1 / σ) ^ (2 * a) := by
            rw [← Real.rpow_add (by positivity)]
            ring_nf
          rw [Real.mul_rpow (by norm_num) (by positivity), h]
          ring
      _ ≤ 12 ^ (2 + 4 * a) * 2 ^ (2 + 4 * a) * (1 / σ) ^ (2 + 4 * a) := by
          gcongr ?_ * ?_ * _
          · exact hup (by norm_num) (by linarith)
          · exact hup (by norm_num) (by linarith)
      _ = (24 * (1 / σ)) ^ (2 + 4 * a) := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num),
            ← Real.mul_rpow (by norm_num) (by positivity)]
          norm_num
      _ ≤ (216 / σ) ^ (2 + 4 * a) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
          rw [mul_one_div]
          gcongr
          norm_num

/-- The constant of the theorem at scale zero, for the coefficients `A s⁻¹` and `X`. -/
theorem caccioppoliNoteBound_rpow_le {A X s t : ℝ} (hA : 1 ≤ A) (hX : 1 ≤ X) (hs : 0 < s)
    (ht : 0 < t) (hst : s + t < 1) :
    (caccioppoliStandardExplicitNoteBoundSplit s t (A * s⁻¹) X / (1 - s - t)) ^
        (2 + 4 * s / (1 - s - t)) * s ^ (-(2 * s / (1 - s - t))) ≤
      (9 * 6561 ^ 2 * X ^ 2 * (324 * A) * 216 / (1 - s - t)) ^ (2 + 4 * s / (1 - s - t)) := by
  set σ := 1 - s - t with hσdef
  have hσ : 0 < σ := by linarith
  set a := s / σ with ha
  have ha0 : 0 < a := div_pos hs hσ
  have h1s : 0 < 1 - s := by linarith
  have hp : 0 < 2 + 4 * a := by linarith
  have hβ : coarseCaccioppoliBeta s t = 2 + 2 * a := by
    rw [coarseCaccioppoliBeta, coarseCaccioppoliSigma, ← hσdef, ha,
      show 2 * (1 - t) = 2 * σ + 2 * s by rw [hσdef]; ring]
    field_simp
  have hq : coarseCaccioppoliPower s t = 2 * a := by
    rw [coarseCaccioppoliPower, coarseCaccioppoliSigma, ← hσdef, ha]
    ring
  have e4 : 4 * s / σ = 4 * a := by rw [ha]; ring
  have e2 : 2 * s / σ = 2 * a := by rw [ha]; ring
  set B : ℝ := 3 * (6 * (2 + 2 * a)) ^ (2 + 2 * a) * (6561 * 6561 * X ^ 2 +
    9 * 4 ^ (2 * a) * 81 ^ (2 * a) * X * X * (A * s⁻¹) ^ (2 * a) * (1 - s) ^ (-(2 * a))) with hB
  have hB0 : 0 ≤ B := by positivity
  have hnote : caccioppoliStandardExplicitNoteBoundSplit s t (A * s⁻¹) X =
      σ * (B + 1) ^ (2 + 4 * a)⁻¹ := by
    unfold caccioppoliStandardExplicitNoteBoundSplit
    simp only [hβ, hq, coarseCaccioppoliStandardRadiusIterationConst_eq_growth,
      coarseCaccioppoliSigma, ← hσdef, e4, max_eq_right (show 1 ≤ 2 + 2 * a by linarith),
      Real.rpow_eq_pow]
    rfl
  rw [e4, e2, hnote, mul_div_cancel_left₀ _ hσ.ne', ← Real.rpow_mul (by linarith),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]
  set S : ℝ := s ^ (-(2 * a)) * (1 - s) ^ (-(2 * a)) with hS
  have hge : ∀ {x : ℝ}, 0 < x → x ≤ 1 → 1 ≤ x ^ (-(2 * a)) := fun hx hx1 ↦
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by linarith)
  have hS1 : 1 ≤ S := one_le_mul_of_one_le_of_one_le (hge hs (by linarith)) (hge h1s (by linarith))
  have hF1 : 1 ≤ (324 * A) ^ (2 * a) := Real.one_le_rpow (by linarith) (by linarith)
  set F := (324 * A) ^ (2 * a) with hF
  set G := (12 * (1 + a)) ^ (2 + 2 * a) with hG
  have hG1 : 1 ≤ G := Real.one_le_rpow (by linarith) (by linarith)
  have hBeq : B = 3 * G * (6561 * 6561 * X ^ 2 + 9 * X ^ 2 * (F * S)) := by
    have h1 : (A * s⁻¹) ^ (2 * a) = A ^ (2 * a) * s ^ (-(2 * a)) := by
      rw [Real.mul_rpow (by linarith) (by positivity), Real.inv_rpow hs.le, Real.rpow_neg hs.le]
    have h2 : F = 4 ^ (2 * a) * 81 ^ (2 * a) * A ^ (2 * a) := by
      rw [hF, ← Real.mul_rpow (by norm_num) (by norm_num),
        ← Real.mul_rpow (by norm_num) (by linarith)]
      norm_num
    rw [hB, h1, h2, hS, hG, show 6 * (2 + 2 * a) = 12 * (1 + a) by ring]
    ring
  have hFS : 1 ≤ F * S := one_le_mul_of_one_le_of_one_le hF1 hS1
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX
  have hbound : B + 1 ≤ 9 * 6561 ^ 2 * X ^ 2 * F * (G * S) := by
    rw [hBeq]
    have hXF : 1 ≤ X ^ 2 * (F * S) := one_le_mul_of_one_le_of_one_le hX2 hFS
    have hXX : X ^ 2 ≤ X ^ 2 * (F * S) := le_mul_of_one_le_right (by positivity) hFS
    have h1 : 6561 * 6561 * X ^ 2 + 9 * X ^ 2 * (F * S) ≤ 2 * 6561 ^ 2 * (X ^ 2 * (F * S)) := by
      nlinarith
    have h2 : 1 ≤ G * (X ^ 2 * (F * S)) := one_le_mul_of_one_le_of_one_le hG1 hXF
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * G by linarith)
    calc _ ≤ 3 * G * (2 * 6561 ^ 2 * (X ^ 2 * (F * S))) + 1 := by linarith
      _ ≤ 9 * 6561 ^ 2 * (G * (X ^ 2 * (F * S))) := by nlinarith
      _ = _ := by ring
  have hSs : S * s ^ (-(2 * a)) = s ^ (-(4 * a)) * (1 - s) ^ (-(2 * a)) := by
    rw [hS, mul_right_comm, ← Real.rpow_add hs]
    ring_nf
  have hup : ∀ {c e : ℝ}, 1 ≤ c → e ≤ 2 + 4 * a → c ^ e ≤ c ^ (2 + 4 * a) := fun hc he ↦
    Real.rpow_le_rpow_of_exponent_le hc he
  have hK : 1 ≤ 9 * 6561 ^ 2 * X ^ 2 := by linarith
  calc (B + 1) * s ^ (-(2 * a))
      ≤ 9 * 6561 ^ 2 * X ^ 2 * F * (G * S) * s ^ (-(2 * a)) := by gcongr
    _ = (9 * 6561 ^ 2 * X ^ 2) ^ (1 : ℝ) * F *
          (G * (s ^ (-(4 * a)) * (1 - s) ^ (-(2 * a)))) := by
        rw [← hSs, Real.rpow_one]
        ring
    _ ≤ (9 * 6561 ^ 2 * X ^ 2) ^ (2 + 4 * a) * (324 * A) ^ (2 + 4 * a) *
          (216 / σ) ^ (2 + 4 * a) := by
        gcongr ?_ * ?_ * ?_
        · exact hup hK (by linarith)
        · exact hup (by linarith) (by linarith)
        · exact core_scalar_le hs hσ (by linarith)
    _ = _ := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        ring

/-- The constant at scale zero is nonnegative. -/
theorem caccioppoliNoteBound_nonneg {A X s t : ℝ} (hA : 1 ≤ A) (hX : 1 ≤ X) (hs : 0 < s)
    (ht : 0 < t) (hst : s + t < 1) :
    0 ≤ caccioppoliStandardExplicitNoteBoundSplit s t (A * s⁻¹) X := by
  have hσ : 0 < 1 - s - t := by linarith
  have h1t : 0 < 1 - t := by linarith
  have h1s : 0 < 1 - s := by linarith
  have hR := coarseCaccioppoliStandardRadiusIterationConst_nonneg (β := coarseCaccioppoliBeta s t)
    (by unfold coarseCaccioppoliBeta coarseCaccioppoliSigma; positivity)
  unfold caccioppoliStandardExplicitNoteBoundSplit
  simp only [Real.rpow_eq_pow, coarseCaccioppoliSigma]
  positivity

end AnomalousScaling
