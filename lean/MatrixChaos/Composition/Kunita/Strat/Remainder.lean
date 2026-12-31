module

public import MatrixChaos.Composition.Kunita.Strat.Young
public import MatrixChaos.Composition.Kunita.Sum.Taylor
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-! # The Taylor remainder of a step, in `[0, ∞]`

For an increment `f` with Hessian majorant `Θ (1 + ‖y‖)²` the remainder
`f x' - f x - f'(x)(x' - x)` has `‖·‖ₑ ≤ Θ (1 + max ‖x‖ ‖x'‖)² ‖x' - x‖ₑ²`, and the first moment of
this bound is of order `s³` for steps of size `s²`: `Θ` and `‖x' - x‖²` are of orders `s` and `s²`
(`sections/07-pf-composition.tex:3`, the Stratonovich correction of Kunita's sums).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MatrixChaos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taylor's remainder with a random Hessian majorant. -/
theorem strat_enorm_taylor_le {f : E → E} (hf : ContDiff ℝ 2 f) {Θ : ℝ≥0∞}
    (hΘ : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ₑ ≤ Θ * ENNReal.ofReal ((1 + ‖y‖) ^ 2)) (x x' : E) :
    ‖f x' - f x - fderiv ℝ f x (x' - x)‖ₑ ≤
      Θ * ENNReal.ofReal ((1 + max ‖x‖ ‖x'‖) ^ 2) * ‖x' - x‖ₑ ^ 2 := by
  by_cases hΘt : Θ = ⊤
  · by_cases hx : x' = x
    · simp [hx]
    · have : ‖x' - x‖ₑ ≠ 0 := by simpa [sub_eq_zero] using hx
      have h2 : ENNReal.ofReal ((1 + max ‖x‖ ‖x'‖) ^ 2) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (by positivity)).ne'
      simp [hΘt, h2, this]
  lift Θ to ℝ≥0 using hΘt
  set R := max ‖x‖ ‖x'‖
  have hK : ∀ y, ‖y‖ ≤ R → ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ (Θ : ℝ) * (1 + R) ^ 2 := fun y hy => by
    have h1 := hΘ y
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Θ.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by gcongr) Θ.coe_nonneg)
  have := norm_taylor_remainder_le hf hK (le_max_left _ _) (le_max_right _ _ : ‖x'‖ ≤ R)
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul Θ.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [this])

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The first moment of the remainder bound is of order `s³`. -/
theorem strat_lintegral_remainder_le {Θ W z : Ω → ℝ≥0∞} (hΘ : Measurable Θ) (hW : Measurable W)
    {s CΘ M K : ℝ} (hs : 0 < s) (hCΘ : 0 ≤ CΘ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hΘ4 : ∫⁻ ω, Θ ω ^ 4 ∂P ≤ ENNReal.ofReal (CΘ * s ^ 4))
    (hW4 : ∫⁻ ω, W ω ^ 4 ∂P ≤ ENNReal.ofReal M)
    (hz4 : ∫⁻ ω, z ω ^ 4 ∂P ≤ ENNReal.ofReal (K * s ^ 4)) :
    ∫⁻ ω, Θ ω * W ω * z ω ^ 2 ∂P ≤ ENNReal.ofReal ((CΘ + M + K) * s ^ 3) := by
  have hs2 : 0 < s ^ 2 := by positivity
  have h1 : ∫⁻ ω, (Θ ω * W ω) ^ 2 ∂P ≤ ENNReal.ofReal ((CΘ + M) * s ^ 2) := by
    have := strat_lintegral_mul_le (P := P) (f := fun ω => Θ ω ^ 2) (g := fun ω => W ω ^ 2)
      (α := CΘ * s ^ 4) (β := M) (hΘ.pow_const 2) (σ := (s ^ 2)⁻¹) (inv_pos.2 hs2) (by positivity) hM
      (by simpa only [← pow_mul] using hΘ4) (by simpa only [← pow_mul] using hW4)
    simp only [mul_pow] at this ⊢
    refine this.trans (le_of_eq ?_)
    congr 1
    field_simp
  have h2 := strat_lintegral_mul_le (P := P) (f := fun ω => Θ ω * W ω) (g := fun ω => z ω ^ 2)
    (hΘ.mul hW) (σ := s) (α := (CΘ + M) * s ^ 2) (β := K * s ^ 4) hs (by positivity) (by positivity) h1 (by simpa only [← pow_mul] using hz4)
  refine h2.trans (le_of_eq ?_)
  congr 1
  field_simp

end MatrixChaos
