module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AnomalousScaling.Prelim.Count.ExcessMoment
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Subcritical moment for the truncated squared cell error

In `sections/10-bounded.tex:61`, truncation turns the two-regime cell tail into an exponential tail
for the rescaled square. The normalized square has an exponential moment below the tail rate.
-/

public section

open MeasureTheory
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- The subcritical exponential moment used in the intermediate-depth Chernoff estimate. -/
theorem truncatedSquare_exponential_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX₀ : ∀ ω, 0 ≤ X ω) {C c γ : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hγ : 0 < γ)
    (hsmall : γ ≤ c ^ 2 / 2)
    (htail : ∀ u : ℝ, 0 < u →
      μ {ω | u < X ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * u ^ 2 / γ)) +
        C * Real.exp (-(c * u ^ (1 / 2 : ℝ) * Real.exp (c / γ))))) :
    let Y (ω : Ω) := if X ω ≤ 1 then X ω ^ 2 / γ else 0
    Integrable (fun ω ↦ Real.exp (c / 4 * Y ω)) μ ∧
      ∫ ω, Real.exp (c / 4 * Y ω) ∂μ ≤ 1 + C := by
  intro Y
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hYm : Measurable Y := Measurable.ite (measurableSet_le hX measurable_const)
    ((hX.pow_const (2 : ℕ)).div_const _) measurable_const
  have hY₀ (ω : Ω) : 0 ≤ Y ω := by
    dsimp only [Y]
    split <;> positivity
  have hExp : γ⁻¹ ≤ Real.exp (c / γ) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) 2)
    norm_num
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hγ)).mpr
    have hg : γ ^ 2 * γ⁻¹ = γ := by field_simp
    linarith only [hsmall, show γ⁻¹ * 2 * γ ^ 2 = 2 * γ by linear_combination 2 * hg]
  have hYt (t : ℝ) (ht : 0 ≤ t) :
      μ {ω | ENNReal.ofReal t < ENNReal.ofReal (Y ω)} ≤
        ENNReal.ofReal (2 * C * Real.exp (-(c * t))) := by
    obtain rfl | ht := ht.eq_or_lt
    · refine (measure_mono (Set.subset_univ _)).trans ?_
      rw [measure_univ, mul_zero, neg_zero, Real.exp_zero, mul_one, ENNReal.one_le_ofReal]
      linarith only [hC]
    let u := Real.sqrt (γ * t)
    have hu : 0 < u := Real.sqrt_pos.2 (mul_pos hγ ht)
    have husq : u ^ 2 = γ * t := Real.sq_sqrt (by positivity)
    have huE {ω : Ω} (hω : ENNReal.ofReal t < ENNReal.ofReal (Y ω)) :
        X ω ≤ 1 ∧ u < X ω := by
      have hy := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).1 hω
      have hle : X ω ≤ 1 := by
        by_contra hn
        rw [show Y ω = 0 by simp only [Y, ite_eq_right hn]] at hy
        exact (not_lt_of_ge ht.le) hy
      refine ⟨hle, ?_⟩
      have hxy : t < X ω ^ 2 / γ := by simpa only [Y, ite_eq_left hle] using hy
      apply lt_of_not_ge
      intro hx
      have hsq := pow_le_pow_left₀ (hX₀ ω) hx 2
      rw [husq] at hsq
      linarith only [hsq, (lt_div_iff₀ hγ).1 hxy]
    by_cases h : u < 1
    · have hsmallu : u ^ 2 ≤ u ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hu h.le (by norm_num)
      have hdom : c * u ^ 2 / γ ≤ c * u ^ (1 / 2 : ℝ) * Real.exp (c / γ) := by
        rw [div_eq_mul_inv]
        gcongr
      have hpower : c * u ^ 2 / γ = c * t := by
        rw [husq]
        field_simp
      refine (measure_mono (fun _ hw ↦ (huE hw).2)).trans ((htail u hu).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ C * Real.exp (-(c * t)) + C * Real.exp (-(c * t)) := by
          exact add_le_add (by rw [hpower]) (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (neg_le_neg (hpower ▸ hdom))) hC₀.le)
        _ = _ := by ring
    · have hempty : {ω | ENNReal.ofReal t < ENNReal.ofReal (Y ω)} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ h ((huE hω).2.trans_le (huE hω).1)
      rw [hempty, measure_empty]
      exact zero_le
  have hquant : c / 4 ≤ (2 * c⁻¹)⁻¹ := by
    rw [mul_inv, inv_inv]
    linarith only [hc.le]
  have h := (pre_count_exponential_moment hYm.ennreal_ofReal (A := 2 * C) (τ := c⁻¹)
    (by positivity) (inv_pos.mpr hc) (fun t ht ↦ by
      simpa only [div_eq_mul_inv, inv_inv, neg_mul, mul_comm t c] using hYt t ht)).2
    (c / 4) (by positivity) hquant
  have he (ω : Ω) : (ENNReal.ofReal (Y ω)).toReal = Y ω := ENNReal.toReal_ofReal (hY₀ ω)
  simp_rw [he] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  field_simp [hc.ne']
  ring

end QuenchedIntermittency
