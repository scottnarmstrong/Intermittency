module

public import MatrixChaos.Composition.Signed.Limit.Weighted
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # The `L²` estimate of Proposition 3.4(ii)

`sections/07-pf-composition.tex:25`: the pairings `∫ g(φ_{0,t}(y)) · y dy` converge in `L²` to
`∫ g(φ_∞(y)) · y dy`. For a kernel `G(z, y) = g(z) · y` with `g` smooth of compact support (so
`G(z, y) = 0` for `|z| > R`, and `|G(z, y)| ≤ Λ |y|`), the pointwise `L²` bound
`E|G(X(y), y)|² ≤ Λ² |y|² P(|X(y)| ≤ R)` and the tail bound `(e.pf.comp.tail)` give an integrable
dominating weight; the convergence follows by dominated convergence, instead of the explicit rate
`C e^{-t}` of the paper.
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The weight `a(y) = (1 + |y|)^{-(d+1)}`. -/
private noncomputable def wt (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := ENNReal.ofReal ((1 + ‖y‖) ^ (-((d : ℝ) + 1)))

private theorem wt_sq (y : EuclideanSpace ℝ (Fin d)) : wt d y ^ 2 = ENNReal.ofReal (1 + ‖y‖) ^ 2 *
    ENNReal.ofReal ((1 + ‖y‖) ^ (-((2 * d + 4 : ℕ) : ℝ))) := by
  have hx : 0 < 1 + ‖y‖ := by positivity
  rw [wt, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_natCast (_ ^ (-((d : ℝ) + 1))) 2, ← Real.rpow_mul hx.le,
    ← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_add hx]
  congr 1
  push_cast
  ring

omit [IsProbabilityMeasure P] in
/-- `E|G(A, y)|² ≤ Λ² T a(y)²` from the tail bound `P(|A| ≤ R) ≤ T (1 + |y|)^{-(2d+4)}`. -/
private theorem lintegral_enorm_kernel_sq_le {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {R Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hG0 : ∀ z y, R < ‖z‖ → G z y = 0) (hGb : ∀ z y, |G z y| ≤ Λ * ‖y‖) {A : Ω → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable A) {y : EuclideanSpace ℝ (Fin d)} {T : ℝ≥0∞}
    (hT : P {ω | ‖A ω‖ ≤ R} ≤ T * ENNReal.ofReal ((1 + ‖y‖) ^ (-((2 * d + 4 : ℕ) : ℝ)))) :
    ∫⁻ ω, ‖G (A ω) y‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal Λ ^ 2 * T * wt d y ^ 2 := by
  have hm : MeasurableSet {ω | ‖A ω‖ ≤ R} := measurableSet_le hA.norm measurable_const
  have h1 : ∀ ω, ‖G (A ω) y‖ₑ ^ 2 ≤ ENNReal.ofReal (Λ * ‖y‖) ^ 2 *
      {ω | ‖A ω‖ ≤ R}.indicator 1 ω := by
    intro ω
    by_cases h : ‖A ω‖ ≤ R
    · rw [Set.indicator_of_mem (by exact h)]
      simp only [Pi.one_apply, mul_one]
      gcongr
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hGb _ _)
    · rw [hG0 _ _ (not_le.1 h)]
      simp
  calc ∫⁻ ω, ‖G (A ω) y‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Λ * ‖y‖) ^ 2 * {ω | ‖A ω‖ ≤ R}.indicator 1 ω ∂P := lintegral_mono h1
    _ = ENNReal.ofReal (Λ * ‖y‖) ^ 2 * P {ω | ‖A ω‖ ≤ R} := by
        rw [lintegral_const_mul _ (measurable_one.indicator hm), lintegral_indicator_one hm]
    _ ≤ ENNReal.ofReal (Λ * ‖y‖) ^ 2 * (T * ENNReal.ofReal ((1 + ‖y‖) ^ (-((2 * d + 4 : ℕ) : ℝ)))) := by
        gcongr
    _ ≤ ENNReal.ofReal Λ ^ 2 * ENNReal.ofReal (1 + ‖y‖) ^ 2 *
        (T * ENNReal.ofReal ((1 + ‖y‖) ^ (-((2 * d + 4 : ℕ) : ℝ)))) := by
        gcongr
        rw [ENNReal.ofReal_mul hΛ, mul_pow]
        gcongr
        linarith
    _ = _ := by rw [wt_sq]; ring

omit [IsProbabilityMeasure P] in
private theorem lintegral_enorm_sub_sq_le (u v : ℝ) :
    ‖u - v‖ₑ ^ 2 ≤ 2 * ‖u‖ₑ ^ 2 + 2 * ‖v‖ₑ ^ 2 := by
  simp only [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (u + v)])

/-- **`L²` boundedness of the pairing with the limit field.** -/
theorem lintegral_enorm_sq_integral_kernel_lt_top {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {R Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hGm : Measurable (Function.uncurry G)) (hG0 : ∀ z y, R < ‖z‖ → G z y = 0)
    (hGb : ∀ z y, |G z y| ≤ Λ * ‖y‖) {L : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hL : Measurable (Function.uncurry L))
    {T : ℝ≥0∞} (hTt : T ≠ ⊤)
    (hT : ∀ y, P {ω | ‖L ω y‖ ≤ R} ≤ T * ENNReal.ofReal ((1 + ‖y‖) ^ (-((2 * d + 4 : ℕ) : ℝ)))) :
    ∫⁻ ω, ‖∫ y, G (L ω y) y‖ₑ ^ 2 ∂P < ⊤ := by
  have hF : Measurable (Function.uncurry fun ω y => G (L ω y) y) :=
    hGm.comp (hL.prodMk measurable_snd)
  refine (lintegral_enorm_sq_integral_le_of_weight hF (r := (d : ℝ) + 1)
    (C := ENNReal.ofReal Λ ^ 2 * T) fun y => ?_).trans_lt ?_
  · exact lintegral_enorm_kernel_sq_le hΛ hG0 hGb (hL.comp (measurable_id.prodMk measurable_const)) (hT y)
  · refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hTt.lt_top) ?_
    exact ENNReal.pow_lt_top (lintegral_ofReal_one_add_norm_lt_top (by linarith))

/-- **`L²` convergence of the pairings** (dominated convergence): if `X t(y) → L(y)` in `L²` for
each `y` and all fields satisfy the tail bound `(e.pf.comp.tail)`, then
`E‖∫ (G(X_t(y), y) - G(L(y), y)) dy‖² → 0`. -/
theorem tendsto_lintegral_enorm_sq_integral_kernel_sub {G : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) → ℝ} {R Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hGm : Measurable (Function.uncurry G)) (hG0 : ∀ z y, R < ‖z‖ → G z y = 0)
    (hGb : ∀ z y, |G z y| ≤ Λ * ‖y‖) (hGL : ∀ z z' y, |G z y - G z' y| ≤ Λ * ‖z - z'‖ * ‖y‖)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ t, Measurable (Function.uncurry (X t))) (hL : Measurable (Function.uncurry L))
    {T : ℝ≥0∞} (hTt : T ≠ ⊤)
    (hTX : ∀ t y, P {ω | ‖X t ω y‖ ≤ R} ≤
      T * ENNReal.ofReal ((1 + ‖y‖) ^ (-((2 * d + 4 : ℕ) : ℝ))))
    (hTL : ∀ y, P {ω | ‖L ω y‖ ≤ R} ≤ T * ENNReal.ofReal ((1 + ‖y‖) ^ (-((2 * d + 4 : ℕ) : ℝ))))
    (hΔ : ∀ y, Tendsto (fun t => ∫⁻ ω, ‖X t ω y - L ω y‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun t => ∫⁻ ω, ‖∫ y, (G (X t ω y) y - G (L ω y) y)‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
  have hF : ∀ t, Measurable (Function.uncurry fun ω y => G (X t ω y) y - G (L ω y) y) := fun t =>
    (hGm.comp ((hX t).prodMk measurable_snd)).sub (hGm.comp (hL.prodMk measurable_snd))
  have hwm : Measurable (wt d) := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hw0 : ∀ y, wt d y ≠ 0 := fun y => by
    simp [wt, Real.rpow_pos_of_pos (by positivity : 0 < 1 + ‖y‖)]
  have hwt : ∀ y, wt d y ≠ ⊤ := fun y => ENNReal.ofReal_ne_top
  set C : ℝ≥0∞ := 4 * ENNReal.ofReal Λ ^ 2 * T with hC
  have hint : ∫⁻ y, wt d y < ⊤ := lintegral_ofReal_one_add_norm_lt_top (by linarith)
  -- the dominated integrands
  let g (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
    (wt d y)⁻¹ * ∫⁻ ω, ‖G (X t ω y) y - G (L ω y) y‖ₑ ^ 2 ∂P
  have hdom : ∀ t y, g t y ≤ C * wt d y := fun t y => by
    have h1 := lintegral_enorm_kernel_sq_le hΛ hG0 hGb
      (hX t |>.comp (measurable_id.prodMk measurable_const)) (hTX t y)
    have h2 := lintegral_enorm_kernel_sq_le hΛ hG0 hGb
      (hL.comp (measurable_id.prodMk measurable_const)) (hTL y)
    have h3 : ∫⁻ ω, ‖G (X t ω y) y - G (L ω y) y‖ₑ ^ 2 ∂P ≤
        2 * ∫⁻ ω, ‖G (X t ω y) y‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖G (L ω y) y‖ₑ ^ 2 ∂P := by
      have hm1 : Measurable fun ω => ‖G (X t ω y) y‖ₑ ^ 2 :=
        (hGm.comp (((hX t).comp (measurable_id.prodMk measurable_const)).prodMk
          measurable_const)).enorm.pow_const 2
      have hm2 : Measurable fun ω => ‖G (L ω y) y‖ₑ ^ 2 :=
        (hGm.comp ((hL.comp (measurable_id.prodMk measurable_const)).prodMk
          measurable_const)).enorm.pow_const 2
      rw [← lintegral_const_mul _ hm1, ← lintegral_const_mul _ hm2,
        ← lintegral_add_left (hm1.const_mul 2)]
      exact lintegral_mono fun ω => lintegral_enorm_sub_sq_le _ _
    calc g t y ≤ (wt d y)⁻¹ * (4 * (ENNReal.ofReal Λ ^ 2 * T * wt d y ^ 2)) := by
          show (wt d y)⁻¹ * _ ≤ _
          gcongr
          calc _ ≤ _ := h3
            _ ≤ 2 * (ENNReal.ofReal Λ ^ 2 * T * wt d y ^ 2) +
                2 * (ENNReal.ofReal Λ ^ 2 * T * wt d y ^ 2) :=
              add_le_add (mul_le_mul_right h1 2) (mul_le_mul_right h2 2)
            _ = _ := by ring
      _ = C * wt d y := by
          have h1 := ENNReal.inv_mul_cancel (hw0 y) (hwt y)
          calc _ = ((wt d y)⁻¹ * wt d y) * (C * wt d y) := by rw [hC]; ring
            _ = _ := by rw [h1, one_mul]
  have hlim : ∀ y, Tendsto (fun t => g t y) atTop (𝓝 0) := fun y => by
    have hb : ∀ t, g t y ≤ (wt d y)⁻¹ * (ENNReal.ofReal (Λ * ‖y‖) ^ 2 *
        ∫⁻ ω, ‖X t ω y - L ω y‖ₑ ^ 2 ∂P) := fun t => by
      show (wt d y)⁻¹ * _ ≤ _
      gcongr
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun ω => ?_
      have h := hGL (X t ω y) (L ω y) y
      rw [← mul_pow, Real.enorm_eq_ofReal_abs, ← ofReal_norm (X t ω y - L ω y), ← ENNReal.ofReal_mul
        (by positivity)]
      gcongr
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun t => zero_le) hb
    have h1 := ENNReal.Tendsto.const_mul (hΔ y)
      (Or.inr (by simp : ENNReal.ofReal (Λ * ‖y‖) ^ 2 ≠ ⊤))
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.inv_ne_top.2 (hw0 y)))
    simpa using h2
  have hD := tendsto_lintegral_filter_of_dominated_convergence (l := atTop) (μ := volume)
    (F := g) (f := fun _ => 0) (fun y => C * wt d y)
    (.of_forall fun t => ((hwm.inv).mul (((hF t).enorm.pow_const 2).lintegral_prod_left')))
    (.of_forall fun t => .of_forall fun y => hdom t y)
    (by rw [lintegral_const_mul _ hwm]; exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) hTt) hint.ne)
    (.of_forall hlim)
  simp only [lintegral_zero] at hD
  have hA := ENNReal.Tendsto.const_mul hD (Or.inr hint.ne : (0 : ℝ≥0∞) ≠ 0 ∨ ∫⁻ y, wt d y ≠ ⊤)
  rw [mul_zero] at hA
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun t => zero_le)
    (fun t => lintegral_enorm_sq_integral_le (hF t) hwm hw0 hwt)

end MatrixChaos
