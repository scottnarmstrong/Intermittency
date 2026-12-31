module

public import MatrixChaos.Comparisons.CompSkew.Conv
public import MatrixChaos.Comparisons.CompSkew.Mollify
import MatrixChaos.Comparisons.CompSkew.Laplace

/-! # Deconvolution of the Gaussian smoothing

`sections/11-pf-comparisons.tex:46`: if `f` is continuous with `∫ e^{-|y|²/(4σ²)} |f| < ∞` and
`∫ (𝖯_τ ζ) f = 0` for the mollifiers `ζ` centred at a dense set, then `𝖯_τ f ≡ 0` (continuity), the
Laplace transform of `e^{-|y|²/(2τ)} f` vanishes, and `f = 0`.
-/

public section

open MeasureTheory

namespace MatrixChaos

variable {d : ℕ} {σ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `u(σ² ξ) = K ∫ e^{⟨ξ, y⟩} e^{-|y|²/(2σ²)} f(y) dy` with `K ≠ 0`. -/
private theorem gaussConv_eq (hσ : 0 < σ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    gaussConv σ f (σ ^ 2 • ξ) = ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖σ ^ 2 • ξ‖ ^ 2 / (2 * σ ^ 2))) *
      ∫ y, Real.exp (inner ℝ ξ y) * (Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2)) * f y) := by
  rw [gaussConv, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [gaussKernel, norm_sub_sq_real, real_inner_smul_left]
  have hs : σ ^ 2 ≠ 0 := by positivity
  have : Real.exp (-(‖σ ^ 2 • ξ‖ ^ 2 - 2 * (σ ^ 2 * inner ℝ ξ y) + ‖y‖ ^ 2) / (2 * σ ^ 2)) =
      Real.exp (-‖σ ^ 2 • ξ‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (inner ℝ ξ y) *
        Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [this]
  ring

/-- **Deconvolution.** -/
theorem eq_zero_of_integral_gaussSmooth_mollifier (hσ : 0 < σ) (hf : Continuous f)
    (hI : Integrable fun y => gaussWeight σ y * f y) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Dense D) (h : ∀ c ∈ D, ∀ n : ℕ, ∫ y, gaussSmooth (mollifier n c) σ y * f y = 0) :
    f = 0 := by
  have hu : gaussConv σ f = 0 := by
    refine (continuous_gaussConv hσ hf hI).ext_on hD continuous_const fun c hc => ?_
    refine eq_zero_of_integral_mollifier (continuous_gaussConv hσ hf hI) fun n => ?_
    rw [integral_mul_gaussConv hσ hf hI (continuous_mollifier n c)
      (mollifier n c).hasCompactSupport]
    exact h c hc n
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun y => Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2)) * f y with hg
  have hgm : Measurable g := (by fun_prop : Continuous g).measurable
  have hgI : ∀ ξ : EuclideanSpace ℝ (Fin d), Integrable fun y => Real.exp (inner ℝ ξ y) * g y := by
    intro ξ
    refine Integrable.mono' (hI.norm.const_mul (Real.exp (σ ^ 2 * ‖ξ‖ ^ 2)))
      (by fun_prop : Continuous fun y => Real.exp (inner ℝ ξ y) * g y).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    simp only [hg, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), gaussWeight]
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, mul_assoc, ← mul_assoc _ (Real.exp _),
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine Real.exp_le_exp.2 ?_
    have h1 : inner ℝ ξ y ≤ ‖ξ‖ * ‖y‖ := real_inner_le_norm _ _
    have h2 : ‖ξ‖ * ‖y‖ ≤ σ ^ 2 * ‖ξ‖ ^ 2 + ‖y‖ ^ 2 / (4 * σ ^ 2) := by
      have : 0 < σ ^ 2 := by positivity
      rw [← sub_nonneg]
      have : σ ^ 2 * ‖ξ‖ ^ 2 + ‖y‖ ^ 2 / (4 * σ ^ 2) - ‖ξ‖ * ‖y‖ =
          (σ * ‖ξ‖ - ‖y‖ / (2 * σ)) ^ 2 := by field_simp; ring
      rw [this]; positivity
    have e1 : -‖y‖ ^ 2 / (2 * σ ^ 2) = -(2 * (‖y‖ ^ 2 / (4 * σ ^ 2))) := by field_simp; ring
    have e2 : -‖y‖ ^ 2 / (4 * σ ^ 2) = -(‖y‖ ^ 2 / (4 * σ ^ 2)) := by ring
    rw [e1, e2]
    linarith
  have hg0 := ae_eq_zero_of_integral_exp_inner_mul_eq_zero hgm hgI fun ξ => by
    have h1 := gaussConv_eq hσ f ξ
    rw [hu, Pi.zero_apply] at h1
    have hK : 0 < (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖σ ^ 2 • ξ‖ ^ 2 / (2 * σ ^ 2)) :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
    exact (mul_eq_zero.1 h1.symm).resolve_left hK.ne'
  refine (Continuous.ae_eq_iff_eq volume hf continuous_const).1 ?_
  filter_upwards [hg0] with y hy
  exact (mul_eq_zero.1 hy).resolve_left (Real.exp_pos _).ne'

end MatrixChaos
