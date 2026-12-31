module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Fourier symbol of a mollifier

For a nonnegative integrable kernel `κ` of integral one: `|𝓕κ| ≤ 1`, and if `κ` vanishes outside the ball of
radius `ε`, `|𝓕κ(ξ) - 1| ≤ 2π ε |ξ|`. Used with `κ = ρ_ε` for `S_ε → id` on `H^s`
(`sections/07-inviscid.tex:225`) and for the mollifier of `Signed/Lift`.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform

variable {d : ℕ}

/-- `|𝓕κ| ≤ 1` for a nonnegative kernel of integral one. -/
theorem sgmol_norm_fourier_le_one {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hnn : ∀ x, 0 ≤ κ x)
    (hint : ∫ x, κ x = 1) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖𝓕 (fun x ↦ (κ x : ℂ)) ξ‖ ≤ 1 := by
  rw [Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc _ = ∫ x, κ x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp [Circle.smul_def, abs_of_nonneg (hnn x)]
    _ ≤ 1 := hint.le

/-- `|𝓕κ(ξ) - 1| ≤ 2π ε |ξ|` for a nonnegative kernel of integral one supported in the ball of radius `ε`. -/
theorem sgmol_norm_fourier_sub_one_le {κ : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hκ : Integrable κ) (hnn : ∀ x, 0 ≤ κ x) (hint : ∫ x, κ x = 1)
    (hsupp : ∀ x, ε < ‖x‖ → κ x = 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖𝓕 (fun x ↦ (κ x : ℂ)) ξ - 1‖ ≤ 2 * Real.pi * ε * ‖ξ‖ := by
  have hint' : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (κ x : ℂ)) := hκ.ofReal
  have h1 : (1 : ℂ) = ∫ x, ((κ x : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, hint]; simp
  have h2 : 𝓕 (fun x ↦ (κ x : ℂ)) ξ - 1 = ∫ x, (𝐞 (-inner ℝ x ξ) - 1 : ℂ) * (κ x : ℂ) := by
    rw [Real.fourier_eq]
    conv_lhs => rw [h1]
    rw [← integral_sub]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul]; ring
    · exact (Real.fourierIntegral_convergent_iff ξ).2 hint'
    · exact hint'
  rw [h2]
  refine (norm_integral_le_of_norm_le (hκ.const_mul (2 * Real.pi * ε * ‖ξ‖))
    (Filter.Eventually.of_forall fun x ↦ ?_)).trans ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn x)]
    by_cases hx : ε < ‖x‖
    · simp [hsupp x hx]
    · have hb : ‖(𝐞 (-inner ℝ x ξ) : ℂ) - 1‖ ≤ 2 * Real.pi * ε * ‖ξ‖ := by
        rw [Real.fourierChar_apply, mul_comm]
        refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        calc 2 * Real.pi * |inner ℝ x ξ| ≤ 2 * Real.pi * (‖x‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x ξ) (by positivity)
          _ ≤ 2 * Real.pi * (ε * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (not_lt.1 hx) (norm_nonneg _))
                (by positivity)
          _ = _ := by ring
      exact mul_le_mul_of_nonneg_right hb (hnn x)
  · rw [integral_const_mul, hint, mul_one]

end IntermittentField
