module

public import MatrixChaos.Composition.Kunita.Strat.Jac.RemHolder
import MatrixChaos.Composition.Kunita.Strat.Young
import MatrixChaos.Composition.Moments.Jets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.Convex

/-! # The second-order Taylor remainder of the Jacobian field of a flow driver

For an increment `f = V_{u'} - V_u` of a flow driver of size `u' - u = s²` and points `X` (`𝓕 u`-measurable)
and `X'` with `E ‖X' - X‖^{10} ≲ s^{10}`, the remainder `f'(X') - f'(X) - f''(X)(X' - X)` is bounded by a
measurable `g` with `E g² ≤ C (1 + K) s⁵`, hence `ε = O(√s)`: the hypothesis `hRem` of
`IsFlowDriver.exists_lintegral_jac_strat_le`. The route is the mean value inequality for `f''` along
the segment, the random Hölder constant of `f''` around `X` (`IsFlowDriver.exists_hessian_holder`),
and the Young inequality at scale `s` (`sections/01-statements.tex:243-245`;
`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

universe u

variable {d : ℕ} {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The mean value inequality for the second-order Taylor remainder of `Df`. -/
private theorem rem_taylor {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 3 f) (x x' : EuclideanSpace ℝ (Fin d)) {C : ℝ}
    (hC : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ ‖x' - x‖ →
      ‖fderiv ℝ (fderiv ℝ f) (x + y) - fderiv ℝ (fderiv ℝ f) x‖ ≤ C) :
    ‖fderiv ℝ f x' - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) x (x' - x)‖ ≤ C * ‖x' - x‖ := by
  have hf1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (m := 2) (by norm_num)
  have hd : ∀ y, HasFDerivAt (fun y => fderiv ℝ f y - fderiv ℝ (fderiv ℝ f) x y)
      (fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x) y := fun y =>
    ((hf1.differentiable (by norm_num) y).hasFDerivAt).sub (fderiv ℝ (fderiv ℝ f) x).hasFDerivAt
  have := (convex_closedBall x ‖x' - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y => fderiv ℝ f y - fderiv ℝ (fderiv ℝ f) x y) (C := C)
    (fun y _ => (hd y).hasFDerivWithinAt) (fun y hy => by
      have := hC (y - x) (by simpa [dist_eq_norm] using hy)
      rwa [add_sub_cancel] at this)
    (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp [dist_eq_norm] : x' ∈ Metric.closedBall x ‖x' - x‖)
  have e : fderiv ℝ f x' - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) x (x' - x) =
      (fderiv ℝ f x' - fderiv ℝ (fderiv ℝ f) x x') - (fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) x x) := by
    rw [map_sub]; abel
  rw [e]; exact this

private theorem rem_enorm_eq_zero (d : ℕ)
    {a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (h : a = 0) : ‖a‖ₑ = 0 := by
  have : ‖a‖ = 0 := by
    rw [h]; exact norm_zero (E := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  rw [← ofReal_norm, this]; simp

/-- The pointwise bound of the Taylor remainder from the Hölder-type bound of `f''` around `x`. -/
private theorem rem_pointwise {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 3 f) (x x' : EuclideanSpace ℝ (Fin d)) {Φ : ℝ≥0∞}
    (hΦ : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fderiv ℝ f) (x + y) - fderiv ℝ (fderiv ℝ f) x‖ₑ ^ 2 ≤
        Φ ^ 2 * ENNReal.ofReal (16 * ‖y‖ + 4096 * ‖y‖ ^ 3)) :
    ‖fderiv ℝ f x' - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) x (x' - x)‖ₑ ^ 2 ≤
      Φ ^ 2 * ENNReal.ofReal (16 * ‖x' - x‖ ^ 3 + 4096 * ‖x' - x‖ ^ 5) := by
  set t : ℝ := ‖x' - x‖ with ht
  by_cases hΦt : Φ = ⊤
  · by_cases ht0 : t = 0
    · have hx : x' = x := sub_eq_zero.1 (norm_eq_zero.1 ht0)
      have h0 : fderiv ℝ f x' - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) x (x' - x) = 0 := by
        rw [hx, sub_self, sub_self, map_zero, sub_self]
      rw [rem_enorm_eq_zero d h0]; simp
    · have : 0 < ENNReal.ofReal (16 * t ^ 3 + 4096 * t ^ 5) :=
        ENNReal.ofReal_pos.2 (by have := lt_of_le_of_ne (norm_nonneg (x' - x)) (Ne.symm ht0); positivity)
      simp [hΦt, this.ne']
  · set c : ℝ := Φ.toReal with hc
    have hΦc : Φ = ENNReal.ofReal c := (ENNReal.ofReal_toReal hΦt).symm
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    have ht0 : 0 ≤ t := norm_nonneg _
    have hH : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ t →
        ‖fderiv ℝ (fderiv ℝ f) (x + y) - fderiv ℝ (fderiv ℝ f) x‖ ≤ Real.sqrt (c ^ 2 * (16 * t + 4096 * t ^ 3)) :=
      fun y hy => by
      have h1 := hΦ y
      rw [hΦc, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow hc0,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
      refine Real.le_sqrt_of_sq_le (h1.trans ?_)
      have := norm_nonneg y
      gcongr
    have h2 := rem_taylor hf x x' hH
    have h3 : ‖fderiv ℝ f x' - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) x (x' - x)‖ ^ 2 ≤
        c ^ 2 * (16 * t ^ 3 + 4096 * t ^ 5) := by
      calc _ ≤ (Real.sqrt (c ^ 2 * (16 * t + 4096 * t ^ 3)) * t) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hΦc, ← ENNReal.ofReal_pow hc0,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h3

omit [IsProbabilityMeasure P] in
/-- `E Φ² (16 T³ + 4096 T⁵)` from the moments `E Φ⁴ ≲ s⁴` and `E T^{10} ≲ s^{10}` (Young at scale `s`). -/
private theorem rem_young_bound [IsProbabilityMeasure P] {Φ T : Ω → ℝ≥0∞} (hΦ : Measurable Φ)
    (hT : Measurable T) {s A K : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (h4 : ∫⁻ ω, Φ ω ^ 4 ∂P ≤ ENNReal.ofReal (A * s ^ 4))
    (h10 : ∫⁻ ω, T ω ^ 10 ∂P ≤ ENNReal.ofReal (K * s ^ 10)) :
    ∫⁻ ω, Φ ω ^ 2 * (ENNReal.ofReal 16 * T ω ^ 3 + ENNReal.ofReal 4096 * T ω ^ 5) ∂P ≤
      ENNReal.ofReal (4112 * (A + 1) * (1 + K) * s ^ 5) := by
  have h6 : ∫⁻ ω, T ω ^ 6 ∂P ≤ ENNReal.ofReal ((1 + K) * s ^ 6) :=
    strat_lintegral_pow_le (by norm_num) hs hK h10
  have hΦ2 : ∫⁻ ω, (Φ ω ^ 2) ^ 2 ∂P ≤ ENNReal.ofReal (A * s ^ 4) := by
    simpa only [← pow_mul] using h4
  have y1 := strat_lintegral_mul_le (P := P) (f := fun ω => Φ ω ^ 2) (g := fun ω => T ω ^ 3)
    (hΦ.pow_const 2) hs (α := A * s ^ 4) (β := (1 + K) * s ^ 6) (by positivity) (by positivity) hΦ2
    (by simpa only [← pow_mul, Nat.reduceMul] using h6)
  have y2 := strat_lintegral_mul_le (P := P) (f := fun ω => Φ ω ^ 2) (g := fun ω => T ω ^ 5)
    (hΦ.pow_const 2) hs (α := A * s ^ 4) (β := K * s ^ 10) (by positivity) (by positivity) hΦ2
    (by simpa only [← pow_mul, Nat.reduceMul] using h10)
  have hm1 : Measurable fun ω => ENNReal.ofReal 16 * (Φ ω ^ 2 * T ω ^ 3) :=
    ((hΦ.pow_const 2).mul (hT.pow_const 3)).const_mul _
  calc ∫⁻ ω, Φ ω ^ 2 * (ENNReal.ofReal 16 * T ω ^ 3 + ENNReal.ofReal 4096 * T ω ^ 5) ∂P
      = ENNReal.ofReal 16 * ∫⁻ ω, Φ ω ^ 2 * T ω ^ 3 ∂P +
        ENNReal.ofReal 4096 * ∫⁻ ω, Φ ω ^ 2 * T ω ^ 5 ∂P := by
        rw [← lintegral_const_mul (f := fun ω => Φ ω ^ 2 * T ω ^ 3) _
            ((hΦ.pow_const 2).mul (hT.pow_const 3)),
          ← lintegral_const_mul (f := fun ω => Φ ω ^ 2 * T ω ^ 5) _
            ((hΦ.pow_const 2).mul (hT.pow_const 5)), ← lintegral_add_left hm1]
        exact lintegral_congr fun ω => by ring
    _ ≤ ENNReal.ofReal 16 * ENNReal.ofReal (s * (A * s ^ 4) + s⁻¹ * ((1 + K) * s ^ 6)) +
        ENNReal.ofReal 4096 * ENNReal.ofReal (s * (A * s ^ 4) + s⁻¹ * (K * s ^ 10)) :=
        add_le_add (mul_le_mul' le_rfl y1) (mul_le_mul' le_rfl y2)
    _ = ENNReal.ofReal (16 * (s * (A * s ^ 4) + s⁻¹ * ((1 + K) * s ^ 6)) +
        4096 * (s * (A * s ^ 4) + s⁻¹ * (K * s ^ 10))) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : s * (A * s ^ 4) = A * s ^ 5 := by ring
        have e2 : s⁻¹ * ((1 + K) * s ^ 6) = (1 + K) * s ^ 5 := by field_simp
        have e3 : s⁻¹ * (K * s ^ 10) = K * s ^ 9 := by field_simp
        have h9 : K * s ^ 9 ≤ K * s ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hs1 (by norm_num)) hK
        rw [e1, e2, e3]
        have h5 : 0 ≤ s ^ 5 := by positivity
        nlinarith [mul_nonneg hA hK, mul_nonneg (mul_nonneg hA hK) h5, mul_nonneg hA h5,
          mul_nonneg hK h5, mul_le_mul_of_nonneg_left h9 (by norm_num : (0 : ℝ) ≤ 4096)]

/-- A square root in `[0, ∞]`. -/
private theorem rem_sqrt {B x : ℝ≥0∞} (h : x ^ 2 ≤ B) :
    x ≤ B ^ ((1 : ℝ) / 2) ∧ (B ^ ((1 : ℝ) / 2)) ^ 2 = B := by
  refine ⟨?_, ?_⟩
  · calc x = (x ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow h (by norm_num)
  · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private theorem rem_ofReal_poly (z : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (16 * ‖z‖ ^ 3 + 4096 * ‖z‖ ^ 5) =
      ENNReal.ofReal 16 * ‖z‖ₑ ^ 3 + ENNReal.ofReal 4096 * ‖z‖ₑ ^ 5 := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The second-order Taylor remainder of `Df` between an adapted point and a nearby point.**
The remainder is bounded by a measurable `g` with `E g² ≤ ε² s⁴` as soon as `ε² ≥ C (1 + K) s`
(so `ε = O(√s)`), when `u' - u = s² ≤ 1` and `E ‖X' - X‖^{10} ≤ K s^{10}`. -/
theorem IsFlowDriver.exists_remainder_bound (h : IsFlowDriver P 𝓕 s₀ Λ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u u' : ℝ≥0}, s₀ ≤ u → u ≤ u' → u' ≤ Λ → ∀ {s K ε : ℝ}, 0 < s → s ≤ 1 →
      ((u' - u : ℝ≥0) : ℝ) = s ^ 2 → 0 ≤ K → C * (1 + K) * s ≤ ε ^ 2 →
      ∀ {X X' : Ω → EuclideanSpace ℝ (Fin d)}, Measurable[𝓕 u] X → Measurable X' →
      ∫⁻ ω, ‖X' ω - X ω‖ₑ ^ 10 ∂P ≤ ENNReal.ofReal (K * s ^ 10) →
      ∃ gR : Ω → ℝ≥0∞, Measurable gR ∧
        (∀ ω, ‖fderiv ℝ (fun y => V u' ω y - V u ω y) (X' ω) -
          fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω) -
          fderiv ℝ (fderiv ℝ (fun y => V u' ω y - V u ω y)) (X ω) (X' ω - X ω)‖ₑ ≤ gR ω) ∧
        ∫⁻ ω, gR ω ^ 2 ∂P ≤ ENNReal.ofReal (ε ^ 2 * s ^ 4) := by
  obtain ⟨C₁, hC₁, hH⟩ := h.exists_hessian_holder
  refine ⟨4112 * (1 + C₁ + 1), by positivity, fun {u u'} hu huu' hu' {s K ε} hs hs1 hδ hK hε
    {X X'} hX hX' hmom => ?_⟩
  obtain ⟨Φ, hΦm, hΦ, hΦy⟩ := hH hu huu' hu' hX
  have hδ' : ((u' - u : ℝ≥0) : ℝ) ^ (((d + 4 : ℕ) : ℝ) / 2) = s ^ (d + 4) := by
    rw [hδ, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s (d + 4)]
    congr 1; push_cast; ring
  rw [hδ'] at hΦ
  have hΦ4 : ∫⁻ ω, Φ ω ^ 4 ∂P ≤ ENNReal.ofReal ((1 + C₁) * s ^ 4) :=
    strat_lintegral_pow_le (by omega) hs hC₁ hΦ
  have hT : Measurable fun ω => ‖X' ω - X ω‖ₑ := (hX'.sub (hX.mono (h.le u) le_rfl)).enorm
  have hB := rem_young_bound (P := P) hΦm hT hs hs1 (by positivity) hK hΦ4 hmom
  set B : Ω → ℝ≥0∞ := fun ω => Φ ω ^ 2 * (ENNReal.ofReal 16 * ‖X' ω - X ω‖ₑ ^ 3 +
    ENNReal.ofReal 4096 * ‖X' ω - X ω‖ₑ ^ 5) with hBdef
  have hpt : ∀ ω, ‖fderiv ℝ (fun y => V u' ω y - V u ω y) (X' ω) -
          fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω) -
          fderiv ℝ (fderiv ℝ (fun y => V u' ω y - V u ω y)) (X ω) (X' ω - X ω)‖ₑ ^ 2 ≤ B ω :=
    fun ω => by
    have := rem_pointwise (h.contDiff_increment u u' ω) (X ω) (X' ω) (hΦ := hΦy ω)
    rwa [rem_ofReal_poly] at this
  refine ⟨fun ω => B ω ^ ((1 : ℝ) / 2), ?_, fun ω => (rem_sqrt (hpt ω)).1, ?_⟩
  · exact (((hΦm.pow_const 2).mul (((hT.pow_const 3).const_mul _).add
      ((hT.pow_const 5).const_mul _)))).pow_const _
  · simp only [fun ω => (rem_sqrt (hpt ω)).2]
    refine hB.trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ s ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hε this]

end MatrixChaos
