module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth one-dimensional cutoff with total variation at most `2`

`sections/07-inviscid.tex:297-299` (the cutoffs `ζ_δ ↑ 𝟙_{A_*}`). `cnid_theta r δ` is smooth, with values in `[0, 1]`,
vanishes for `|t| ≥ r`, equals `1` for `|t| ≤ r - δ`, and `∫_{-r}^{r} |θ'| ≤ 2` (it increases and then decreases).
-/

public section

open MeasureTheory Set

namespace IntermittentField

/-- The cutoff `θ(t) = st((t + r)/δ) st((r - t)/δ)`, `st` the smooth transition. -/
noncomputable def cnid_theta (r δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t + r) / δ) * Real.smoothTransition ((r - t) / δ)

/-- `cnid_theta` is smooth. -/
theorem cnid_theta_contDiff (r δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cnid_theta r δ) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- `cnid_theta` has values in `[0, 1]`. -/
theorem cnid_theta_mem (r δ t : ℝ) : 0 ≤ cnid_theta r δ t ∧ cnid_theta r δ t ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

/-- `cnid_theta` vanishes for `|t| ≥ r`. -/
theorem cnid_theta_eq_zero {r δ t : ℝ} (hδ : 0 < δ) (h : r ≤ |t|) : cnid_theta r δ t = 0 := by
  unfold cnid_theta
  rcases le_abs'.1 h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (show (t + r) / δ ≤ 0 from div_nonpos_of_nonpos_of_nonneg
      (by linarith) hδ.le), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show (r - t) / δ ≤ 0 from div_nonpos_of_nonpos_of_nonneg
      (by linarith) hδ.le), mul_zero]

/-- `cnid_theta` equals `1` for `|t| ≤ r - δ`. -/
theorem cnid_theta_eq_one {r δ t : ℝ} (hδ : 0 < δ) (h : |t| + δ ≤ r) : cnid_theta r δ t = 1 := by
  have h1 := abs_le.1 (show |t| ≤ r - δ by linarith)
  unfold cnid_theta
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith)), one_mul]

/-- The total variation of `cnid_theta` on `[-r, r]` is at most `2`. -/
theorem cnid_theta_integral_deriv_le {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∫ t in (-r)..r, |deriv (cnid_theta r δ) t| ≤ 2 := by
  set A : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t + r) / δ) with hA
  set B : ℝ → ℝ := fun t ↦ Real.smoothTransition ((r - t) / δ) with hB
  have hAc : ContDiff ℝ (⊤ : ℕ∞) A := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hBc : ContDiff ℝ (⊤ : ℕ∞) B := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hAm : Monotone A := fun a b hab ↦ Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hBm : Antitone B := fun a b hab ↦ Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hAd : Differentiable ℝ A := hAc.differentiable (by simp)
  have hBd : Differentiable ℝ B := hBc.differentiable (by simp)
  have hA' : Continuous (deriv A) := hAc.continuous_deriv (by simp)
  have hB' : Continuous (deriv B) := hBc.continuous_deriv (by simp)
  have hθ : cnid_theta r δ = fun t ↦ A t * B t := rfl
  have hder : ∀ t, deriv (cnid_theta r δ) t = deriv A t * B t + A t * deriv B t := fun t ↦ by
    rw [hθ]; exact deriv_mul (hAd t) (hBd t)
  have hA0 : ∀ t, 0 ≤ deriv A t := fun t ↦ hAm.deriv_nonneg
  have hB0 : ∀ t, deriv B t ≤ 0 := fun t ↦ by
    have := (hBm.neg).deriv_nonneg (x := t)
    rwa [deriv.fun_neg, neg_nonneg] at this
  have hle : ∀ t, |deriv (cnid_theta r δ) t| ≤ deriv A t + -deriv B t := fun t ↦ by
    rw [hder]
    have h1 : 0 ≤ B t := Real.smoothTransition.nonneg _
    have h2 : B t ≤ 1 := Real.smoothTransition.le_one _
    have h3 : 0 ≤ A t := Real.smoothTransition.nonneg _
    have h4 : A t ≤ 1 := Real.smoothTransition.le_one _
    rw [abs_le]
    constructor <;> nlinarith [hA0 t, hB0 t, mul_nonneg (hA0 t) h1, mul_nonneg h3 (neg_nonneg.2 (hB0 t)),
      mul_le_mul_of_nonneg_left h2 (hA0 t), mul_le_mul_of_nonneg_left h4 (neg_nonneg.2 (hB0 t))]
  have hint1 : ∫ t in (-r)..r, deriv A t = A r - A (-r) :=
    intervalIntegral.integral_deriv_eq_sub' A rfl (fun t _ ↦ hAd t) hA'.continuousOn
  have hint2 : ∫ t in (-r)..r, deriv B t = B r - B (-r) :=
    intervalIntegral.integral_deriv_eq_sub' B rfl (fun t _ ↦ hBd t) hB'.continuousOn
  have hcont : Continuous fun t ↦ |deriv (cnid_theta r δ) t| := by
    have : Continuous (deriv (cnid_theta r δ)) := (cnid_theta_contDiff r δ).continuous_deriv (by simp)
    fun_prop
  calc ∫ t in (-r)..r, |deriv (cnid_theta r δ) t|
      ≤ ∫ t in (-r)..r, (deriv A t + -deriv B t) :=
        intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
          ((hA'.add hB'.neg).intervalIntegrable _ _) fun t _ ↦ hle t
    _ = (A r - A (-r)) + -(B r - B (-r)) := by
        rw [intervalIntegral.integral_add (f := fun t ↦ deriv A t) (g := fun t ↦ -deriv B t)
          (hA'.intervalIntegrable _ _) ((by fun_prop : Continuous fun t ↦ -deriv B t).intervalIntegrable _ _),
          intervalIntegral.integral_neg, hint1, hint2]
    _ ≤ 2 := by
        have := Real.smoothTransition.nonneg ((-r + r) / δ)
        have := Real.smoothTransition.le_one ((r + r) / δ)
        have := Real.smoothTransition.nonneg ((r - r) / δ)
        have := Real.smoothTransition.le_one ((r - -r) / δ)
        simp only [hA, hB]
        linarith

end IntermittentField
