module

public import MatrixChaos.Comparisons.CompSkew.Conv
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compE
import MatrixChaos.Composition.Signed.Cond.Measurable
import MatrixChaos.Comparisons.CompSkew.Gauss
import Mathlib.MeasureTheory.Integral.Prod

/-! # Almost sure weighted integrability of the field `J : E_1`

`sections/11-pf-comparisons.tex:46`: if `E|f(y)| ≤ C` for all `y`, then almost surely
`∫ e^{-|y|²/(4σ²)} |f(y)| dy < ∞` (Fubini–Tonelli).
-/

public section

open MeasureTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
/-- Each entry of `E_1(y)` is continuous in `y`. -/
theorem continuous_compE_apply {g : ℝ≥0 → ℝ} (hφ : IsCompFlow P W g φ) (ω : Ω) (i j : Fin d) :
    Continuous fun y => compE φ 0 1 ω y i j := by
  have h := ((contDiff_compInvFlow hφ 1 ω).continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin d))))
  exact (continuous_apply j).comp h

/-- A scalar field, jointly measurable and with `E|f(y)| ≤ C`, is almost surely
weighted-integrable. -/
theorem ae_integrable_gaussWeight_mul {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ} {σ C : ℝ}
    (hσ : 0 < σ) (hfm : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) => f p.1 p.2)
    (hf1 : ∀ y, Integrable (fun ω => f ω y) P) (hC : ∀ y, ∫ ω, |f ω y| ∂P ≤ C) :
    ∀ᵐ ω ∂P, Integrable (fun y => gaussWeight σ y * f ω y) := by
  have hw : Integrable (gaussWeight (d := d) σ) := by
    refine (integrable_exp_neg_mul_sq_norm_add (d := d) (b := 1 / (4 * σ ^ 2)) (by positivity)
      0).congr (ae_of_all _ fun y => ?_)
    simp only [gaussWeight, inner_zero_left, add_zero]
    congr 1
    ring
  have hmeas : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) => gaussWeight σ p.2 * f p.1 p.2 :=
    ((continuous_gaussWeight σ).measurable.comp measurable_snd).mul hfm
  have hint : Integrable (fun p : Ω × EuclideanSpace ℝ (Fin d) => gaussWeight σ p.2 * f p.1 p.2)
      (P.prod volume) := by
    refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2
      ⟨ae_of_all _ fun y => (hf1 y).const_mul (gaussWeight σ y), ?_⟩
    refine (hw.mul_const C).mono' hmeas.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have hw0 : 0 ≤ gaussWeight σ y := Real.exp_nonneg _
    simp only [norm_mul, Real.norm_of_nonneg hw0, Real.norm_eq_abs, integral_const_mul]
    rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hC y) hw0
  exact hint.prod_right_ae

end MatrixChaos
