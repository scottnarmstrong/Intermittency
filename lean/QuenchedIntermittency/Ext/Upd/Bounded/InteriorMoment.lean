module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QuenchedIntermittency.Ext.Upd.Bounded.ExpTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # The interior factors: exponential moment of one annular error

The bound (e.b.B) of `sections/10-bounded.tex:141-150`. The function `F(w) = ∑ₗ min (M_*, C₂ βˡ w)`
is replaced by its majorant, a multiple of `min w √w`: the square root absorbs the logarithm at
large `w`, and one exponential tail covers all three regions of the paper. -/

public section

open MeasureTheory
open scoped ENNReal

namespace QuenchedIntermittency

/-- Below `ε₁`: with `K ≥ K₀`, both terms of the sharp tail are at most `e^{-2aK}`. -/
private theorem sharp_exponent_le {c₄ c₅ M Λ A K : ℝ} (hc₄ : 0 < c₄) (hΛ : 1 ≤ Λ) (hK : 0 < K)
    (h₁ : 2 * A ≤ c₄ * K) (h₂ : Real.log (2 + Λ) ≤ c₅ * K / M * Real.log 3) :
    2 * (A * Λ * K) ≤ c₄ * K ^ 2 * (3 : ℝ) ^ (c₅ * K / M) := by
  have h3 : Λ ≤ (3 : ℝ) ^ (c₅ * K / M) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 3)]
    have := (Real.log_le_iff_le_exp (by linarith)).1 h₂
    linarith
  calc
    _ = 2 * A * (K * Λ) := by ring
    _ ≤ c₄ * K * (K * (3 : ℝ) ^ (c₅ * K / M)) := by gcongr
    _ = _ := by ring

/-- Above `ε₁`: with `u = s²`, `s ≥ e = √ε₁`, both terms of the tail are at most `e^{-2t}`. -/
private theorem large_exponent_le {c a g e s t : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hg : 0 < g)
    (he : 0 < e) (he₁ : e ≤ 1) (hs : e ≤ s) (hsmall : 2 * a * g ≤ c ^ 2 * e ^ 3)
    (ht : t * g ≤ a * s) :
    2 * t ≤ c * (s ^ 2) ^ 2 / g ^ 2 ∧ 2 * t ≤ c * s * Real.exp (c / g ^ 2) := by
  have hs₀ : 0 < s := he.trans_le hs
  have hcc : c ^ 2 ≤ c := by nlinarith only [hc, hc₁]
  have hkey : 2 * t ≤ c ^ 2 * e ^ 3 * s / g ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = 2 * g * (t * g) := by ring
      _ ≤ 2 * g * (a * s) := by gcongr
      _ = 2 * a * g * s := by ring
      _ ≤ _ := by gcongr
  refine ⟨hkey.trans ?_, hkey.trans ?_⟩
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      _ ≤ c * s ^ 3 * s := by
        have := pow_le_pow_left₀ he.le hs 3
        exact mul_le_mul_of_nonneg_right (mul_le_mul hcc this (by positivity) hc.le) hs₀.le
      _ = _ := by ring
  · have he3 : e ^ 3 ≤ 1 := pow_le_one₀ he.le he₁
    calc
      _ ≤ c ^ 2 * 1 * s / g ^ 2 := by gcongr
      _ = c * s * (c / g ^ 2) := by ring
      _ ≤ _ := by
        gcongr
        linarith [Real.add_one_le_exp (c / g ^ 2)]

/-- For `X ≥ 1` a constant factor goes into the rate. -/
theorem const_mul_exp_le {b c X : ℝ} (hc : 1 ≤ c) (hX : 1 ≤ X) :
    c * Real.exp (b * X) ≤ Real.exp ((b + Real.log c) * X) := by
  rw [add_mul, Real.exp_add, mul_comm]
  gcongr
  calc
    c = Real.exp (Real.log c) := (Real.exp_log (by linarith)).symm
    _ ≤ _ := Real.exp_le_exp.2 (le_mul_of_one_le_right (Real.log_nonneg hc) hX)

/-- The interior moment from an exponential tail: if `P[V > K √γ] ≤ 2 C₁₀ e^{-2aK/ε}` for
`K₀ ≤ K ≤ ε γ^{-1/2}`, and `V` has the tail of Lemma 10.6(ii) above `ε₁`, then
`E exp(a γ^{-1/2} min(V, √V)) ≤ (1 + 2 C₁₀) e^{a K₀}`. Theorem 3.11 and the bounds for Laplacian and
divergence-form shells use it with three different tails. -/
theorem lintegral_exp_annular_le_of_tail {ε₁ ε C₁₀ c₇ a K₀ γ : ℝ} (hε₁ : 0 < ε₁) (hε₁₁ : ε₁ ≤ 1)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hC₁₀ : 1 ≤ C₁₀) (hc₇ : 0 < c₇) (hc₇₁ : c₇ ≤ 1) (ha : 0 < a)
    (hK₀ : 0 ≤ K₀) (hγ : 0 < γ) (hsmall : 2 * a * Real.sqrt γ ≤ c₇ ^ 2 * Real.sqrt ε₁ ^ 3)
    (hK₀γ : K₀ * Real.sqrt γ ≤ ε) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (V : Ω → ℝ) (hV : Measurable V)
    (h₁ : ∀ K : ℝ, K₀ ≤ K → K ≤ ε * γ ^ (-(1 / 2 : ℝ)) → μ {ω | K * Real.sqrt γ < V ω} ≤
      ENNReal.ofReal (2 * C₁₀ * Real.exp (-(2 * (a * K) / ε))))
    (h₂ : ∀ u : ℝ, ε₁ ≤ u → μ {ω | u < V ω} ≤
      ENNReal.ofReal (C₁₀ * Real.exp (-(c₇ * u ^ 2 / γ)) +
        C₁₀ * Real.exp (-(c₇ * u ^ (1 / 2 : ℝ) * Real.exp (c₇ / γ))))) :
    ∫⁻ ω, ENNReal.ofReal
        (Real.exp (a * γ ^ (-(1 / 2 : ℝ)) * min (V ω) (Real.sqrt (V ω)))) ∂μ ≤
      ENNReal.ofReal ((1 + 2 * C₁₀) * Real.exp (a * K₀)) := by
  let e := Real.sqrt ε₁
  have he : 0 < e := Real.sqrt_pos.2 hε₁
  have he₁ : e ≤ 1 := Real.sqrt_le_one.2 hε₁₁
  let g := Real.sqrt γ
  have hg : 0 < g := Real.sqrt_pos.2 hγ
  have hgsq : g ^ 2 = γ := Real.sq_sqrt hγ.le
  have hginv : γ ^ (-(1 / 2 : ℝ)) = g⁻¹ := by rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow]
  rw [hginv] at h₁ ⊢
  refine lintegral_exp_le_of_tail_above (μ := μ)
    (Y := fun ω ↦ a * g⁻¹ * min (V ω) (Real.sqrt (V ω))) (by fun_prop)
    (A := 2 * C₁₀) (T := a * K₀) (by positivity) (by positivity) fun t ht ↦ ?_
  let K := t / a
  have hKt : a * K = t := mul_div_cancel₀ _ ha.ne'
  have hK : K₀ ≤ K := (le_div_iff₀' ha).2 ht
  have hmem {ω : Ω} (hω : t < a * g⁻¹ * min (V ω) (Real.sqrt (V ω))) :
      K * g < V ω ∧ K * g < Real.sqrt (V ω) := by
    have h : K * g < min (V ω) (Real.sqrt (V ω)) := by
      rw [← hKt, mul_assoc] at hω
      have h'' := lt_of_mul_lt_mul_left hω ha.le
      rwa [inv_mul_eq_div, lt_div_iff₀ hg] at h''
    exact lt_min_iff.1 h
  have hrate {x : ℝ} (hx : 2 * t ≤ x) : ENNReal.ofReal (2 * C₁₀ * Real.exp (-x)) ≤
      ENNReal.ofReal (2 * C₁₀ * Real.exp (-(2 * t))) := ENNReal.ofReal_le_ofReal (by gcongr)
  by_cases hcase : K ≤ ε₁ * g⁻¹
  · by_cases hcase' : K ≤ ε * g⁻¹
    · refine (measure_mono fun ω hω ↦ (hmem hω).1).trans ((h₁ K hK hcase').trans (hrate ?_))
      rw [hKt, le_div_iff₀ hε]
      exact mul_le_of_le_one_right (by linarith [mul_nonneg ha.le hK₀]) hε'
    · have hKε : K₀ ≤ ε * g⁻¹ := by rwa [← div_eq_mul_inv, le_div_iff₀ hg]
      refine (measure_mono fun ω hω ↦ ?_).trans ((h₁ _ hKε le_rfl).trans (hrate ?_))
      · exact (mul_le_mul_of_nonneg_right (not_le.1 hcase').le hg.le).trans_lt (hmem hω).1
      · calc
          2 * t = 2 * (a * K) := by rw [hKt]
          _ ≤ 2 * (a * (1 * g⁻¹)) := by gcongr; exact hcase.trans (by gcongr)
          _ = _ := by field_simp
  · let s := max e (K * g)
    have hs : e ≤ s := le_max_left _ _
    have hs₀ : 0 < s := he.trans_le hs
    have hs' := large_exponent_le hc₇ hc₇₁ hg he he₁ hs hsmall (t := t) (by
      rw [← hKt, mul_assoc]; gcongr; exact le_max_right _ _)
    have hsub : {ω | t < a * g⁻¹ * min (V ω) (Real.sqrt (V ω))} ⊆ {ω | s ^ 2 < V ω} := by
      intro ω hω
      have hm := hmem hω
      have hVe : ε₁ < V ω := by
        refine lt_of_le_of_lt ?_ hm.1
        rw [← div_le_iff₀ hg, div_eq_mul_inv]
        exact (lt_of_not_ge hcase).le
      exact (Real.lt_sqrt hs₀.le).1 (max_lt (Real.sqrt_lt_sqrt hε₁.le hVe) hm.2)
    refine (measure_mono hsub).trans ((h₂ (s ^ 2) ?_).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [← Real.sq_sqrt hε₁.le]
      exact pow_le_pow_left₀ he.le hs 2
    · have h : (s ^ 2) ^ (1 / 2 : ℝ) = s := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs₀.le]
      rw [← hgsq, h]
      exact two_exp_neg_le (by linarith) hs'.1 hs'.2

/-- **(e.b.B)**: the tails of Lemma 10.6(i)-(ii) give
`E exp(A Λ γ^{-1/2} min(V, √V)) ≤ exp(C M Λ log(2+Λ))`, with `C` chosen before `M` and `Λ`. -/
theorem lintegral_exp_annular_le {ε₁ C₈ C₁₀ c₄ c₅ c₇ A : ℝ} (hε : 0 < ε₁) (hε₁ : ε₁ ≤ 1)
    (hC₁₀ : 1 ≤ C₁₀) (hc₄ : 0 < c₄) (hc₅ : 0 < c₅) (hc₇ : 0 < c₇) (hc₇₁ : c₇ ≤ 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 1 ≤ M → ∀ Λ : ℝ, 1 ≤ Λ → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Ω → ℝ),
        Measurable V → (∀ ω, 0 ≤ V ω) →
        (∀ K : ℝ, C₈ * M ≤ K → K ≤ ε₁ * γ ^ (-(1 / 2 : ℝ)) →
          μ {ω | K * Real.sqrt γ < V ω} ≤
            ENNReal.ofReal (C₁₀ * Real.exp (-(c₄ * K ^ 2 * (3 : ℝ) ^ (c₅ * K / M))) +
              C₁₀ * Real.exp (-(c₇ / γ)))) →
        (∀ u : ℝ, ε₁ ≤ u → μ {ω | u < V ω} ≤
          ENNReal.ofReal (C₁₀ * Real.exp (-(c₇ * u ^ 2 / γ)) +
            C₁₀ * Real.exp (-(c₇ * u ^ (1 / 2 : ℝ) * Real.exp (c₇ / γ))))) →
        ∫⁻ ω, ENNReal.ofReal
            (Real.exp (A * Λ * γ ^ (-(1 / 2 : ℝ)) * min (V ω) (Real.sqrt (V ω)))) ∂μ ≤
          ENNReal.ofReal (Real.exp (C * (M * Λ * Real.log (2 + Λ)))) := by
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  let C₉ := max C₈ (max (2 * (A / ε₁) / c₄) (1 / (c₅ * Real.log 3)))
  have hC₉ : 0 < C₉ := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans (le_max_right _ _))
  have hlogC : 0 ≤ Real.log (1 + 2 * C₁₀) := Real.log_nonneg (by linarith)
  refine ⟨A * C₉ + Real.log (1 + 2 * C₁₀), by positivity, fun M hM Λ hΛ ↦ ?_⟩
  set L := Real.log (2 + Λ) with hL
  have hL₁ : 1 ≤ L := hlog3.trans (Real.log_le_log (by norm_num) (by linarith))
  have hML : 1 ≤ M * L := one_le_mul_of_one_le_of_one_le hM hL₁
  let e := Real.sqrt ε₁
  have he : 0 < e := Real.sqrt_pos.2 hε
  have he₁ : e ≤ 1 := Real.sqrt_le_one.2 hε₁
  let a := A * Λ
  have ha : 0 < a := by positivity
  let K₀ := C₉ * (M * L)
  have hK₀ : 0 < K₀ := by positivity
  let δ := min (c₇ ^ 2 * e ^ 3 / (2 * a)) (ε₁ / K₀)
  have hδ : 0 < δ := by positivity
  refine ⟨δ ^ 2, by positivity, fun γ hγ hγ₀ Ω _ μ _ V hV _ h₁ h₂ ↦ ?_⟩
  let g := Real.sqrt γ
  have hg : 0 < g := Real.sqrt_pos.2 hγ
  have hgδ : g ≤ δ := (Real.sqrt_le_left hδ.le).2 hγ₀
  have hsmall : 2 * a * g ≤ c₇ ^ 2 * e ^ 3 :=
    (le_div_iff₀' (by positivity)).1 (hgδ.trans (min_le_left _ _))
  have hginv : γ ^ (-(1 / 2 : ℝ)) = g⁻¹ := by rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow]
  have hmain := lintegral_exp_annular_le_of_tail hε hε₁ hε hε₁ hC₁₀ hc₇ hc₇₁ ha hK₀.le hγ hsmall
    ((le_div_iff₀' hK₀).1 (hgδ.trans (min_le_right _ _))) μ V hV (fun K hK hcase ↦ by
      have hKpos : 0 < K := hK₀.trans_le hK
      have hC₉K {x : ℝ} (hx₀ : x ≤ C₉) : x ≤ K :=
        hx₀.trans ((le_mul_of_one_le_right hC₉.le hML).trans hK)
      refine (h₁ K ?_ hcase).trans (ENNReal.ofReal_le_ofReal ?_)
      · refine le_trans ?_ hK
        calc
          _ ≤ C₉ * M := by gcongr; exact le_max_left _ _
          _ ≤ C₉ * (M * L) := by gcongr; exact le_mul_of_one_le_right (by linarith) hL₁
      refine two_exp_neg_le (by linarith) ?_ ?_
      · rw [show 2 * (a * K) / ε₁ = 2 * (A / ε₁ * Λ * K) by simp only [a]; ring]
        refine sharp_exponent_le hc₄ hΛ hKpos ?_ ?_
        · have := hC₉K ((le_max_left _ _).trans (le_max_right _ _) : 2 * (A / ε₁) / c₄ ≤ C₉)
          rwa [div_le_iff₀' hc₄] at this
        · have h₉ : 1 ≤ C₉ * (c₅ * Real.log 3) := by
            rw [← div_le_iff₀ (by positivity)]
            exact (le_max_right _ _).trans (le_max_right _ _)
          calc
            L ≤ C₉ * (c₅ * Real.log 3) * L := le_mul_of_one_le_left (by linarith) h₉
            _ = c₅ * K₀ / M * Real.log 3 := by dsimp only [K₀]; field_simp
            _ ≤ _ := by gcongr
      · have he3 : e ^ 3 ≤ 1 := pow_le_one₀ he.le he₁
        have hcc : c₇ ^ 2 * e ^ 3 ≤ c₇ := by nlinarith only [hc₇, hc₇₁, he3, pow_pos he 3]
        have hKg : K * g ≤ ε₁ := by
          rwa [hginv, ← div_eq_mul_inv, le_div_iff₀ hg] at hcase
        rw [div_le_div_iff₀ hε hγ, ← Real.sq_sqrt hγ.le]
        calc
          _ = 2 * a * g * (K * g) := by simp only [g]; ring
          _ ≤ c₇ * ε₁ := by gcongr; exact hsmall.trans hcc) h₂
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hx : 1 ≤ M * Λ * L := by
    calc
      1 ≤ M * L * Λ := one_le_mul_of_one_le_of_one_le hML hΛ
      _ = _ := by ring
  rw [show a * K₀ = A * C₉ * (M * Λ * L) by dsimp only [a, K₀]; ring]
  exact const_mul_exp_le (by linarith) hx

end QuenchedIntermittency
