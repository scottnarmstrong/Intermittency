module

public import LagrangianIntermittency.Brownian.Gauss.Project
import Mathlib.Probability.BrownianMotion.Basic

/-!
# The standard Brownian motion `β` along a random direction

`sections/11-law.tex:77`: "Given `F_λ`, the process `β_s := F_λξ·W_s/|F_λξ|` is a standard real
Brownian motion, since `W` is independent of `F_λ`. Hence `β` is independent of `F_λ`, and
`√2 F_λξ·W = √2 |F_λξ| β`." Here `W` is `w/√2` for the path `w` with the law
`brownianPathLaw ⟨1, _⟩ 0`, so that `F_λξ · w = √2 |F_λξ| β`.
-/

public section

open MeasureTheory ProbabilityTheory MarkovProcess SpontaneousStochasticity.Brown Homogenization
open LagrangianIntermittency.Brownian
open scoped NNReal ENNReal

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- The path `s ↦ ⟪v, w s⟫ / (√2 |v|)` of `w` along the direction of `v` (zero if `v = 0`). -/
@[expose] noncomputable def llmixBeta (v : Vec d) (w : ContinuousPath (Vec d)) :
    ContinuousPath ℝ :=
  projPath ((Book.Ch02.vecNorm v)⁻¹ • v) w

/-- `v · w_t = √2 |v| β_t`, for every `v` (including `v = 0`). -/
theorem llmix_vecDot_eq (v : Vec d) (w : ContinuousPath (Vec d)) (t : ℝ≥0) :
    vecDot v (w t) = Real.sqrt 2 * Book.Ch02.vecNorm v * llmixBeta v w t := by
  by_cases hv : v = 0
  · simp [hv, vecDot, llmixBeta]
  have h0 := llgauss_vecNorm_ne_zero hv
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h : vecDot ((Book.Ch02.vecNorm v)⁻¹ • v) (w t) =
      (Book.Ch02.vecNorm v)⁻¹ * vecDot v (w t) := by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [llmixBeta, projPath_apply, h]
  field_simp

/-- `β` is a standard real Brownian motion independent of everything that `v` is a function of:
integrating a functional of `(ω₀, β)` under `P₀ ⊗ brownianPathLaw ⟨1, _⟩ 0` is integrating it under
`P₀ ⊗ brownianMotion 0`, for a random direction `v ≠ 0` (`11-law.tex:77`). -/
theorem llmix_lintegral_beta {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [SFinite P₀]
    {v : Ω₀ → Vec d} (hv0 : ∀ᵐ ω₀ ∂P₀, v ω₀ ≠ 0)
    {g : Ω₀ × ContinuousPath ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω₀, ∫⁻ w, g (ω₀, llmixBeta (v ω₀) w)
        ∂(brownianPathLaw ⟨1, one_pos⟩ (0 : Vec d)).toMeasure ∂P₀ =
      ∫⁻ ω₀, ∫⁻ b, g (ω₀, b) ∂brownianMotion 0 ∂P₀ := by
  refine lintegral_congr_ae ?_
  filter_upwards [hv0] with ω₀ h
  rw [← llgauss_project _ (llgauss_vecNorm_inv_smul h),
    lintegral_map (f := fun b ↦ g (ω₀, b)) (hg.comp measurable_prodMk_left)
      (measurable_projPath_left _)]
  rfl

/-- The value `β_1` is a standard Gaussian variable (`Z := β_1`, `11-law.tex:79`). -/
theorem llmix_lintegral_eval_one {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ b, g (b 1) ∂brownianMotion 0 = ∫⁻ z, g z ∂gaussianReal 0 1 :=
  (llgauss_isPreBrownianReal_brownianMotion.hasLaw_eval 1).lintegral_comp hg.aemeasurable

end LagrangianIntermittency.PathLaw
