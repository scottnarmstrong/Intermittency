module

public import AnomalousScaling.Exports.MatrixOperatorNormP3
public import MatrixChaos.Frozen.Defs.brownianSL
public import Mathlib.Probability.Distributions.Gaussian.Real
public import ScalarMultifractal.Typical.Fluctuations.ScalarTest
import IntermittentField.Corollaries.Moments.Tree
import MatrixChaos.Frozen.aHat_eq
import MatrixChaos.Frozen.bHat_eq
import MatrixChaos.Frozen.hasLaw_log_norm_brownianSL
import Mathlib.MeasureTheory.Group.Integral

/-! # The Brownian side of the fluctuations (Proposition 10.11, Step 1)

Source: `sections/10b-heights.tex:133`. For `Y_B = e^{-H} |F_H ξ|^2` the logarithm is Gaussian with
mean `-c_d H` and variance `2 c_d H`, and the weight `Y_B` shifts the mean:
`E [Y_B f(z_H(Y_B))] = E f(Z)` with `Z` standard normal. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open scoped NNReal

namespace ScalarMultifractal.Typical.Fluctuations

/-- The Gaussian tilt: the weight `e^{σ x - σ² / 2}` shifts the standard normal law by `σ`. -/
theorem integral_tilt_gaussianReal (f : ℝ → ℝ) (σ : ℝ) :
    ∫ x, Real.exp (σ * x - σ ^ 2 / 2) * f (x - σ) ∂gaussianReal 0 1 =
      ∫ x, f x ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_sub_right_eq_self (μ := volume) (fun x ↦ gaussianPDFReal 0 1 x • f x) σ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [← mul_assoc, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 3
  ring

variable {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Mat d}

/-- **The Brownian mean**: `E [Y_B f(z_H(Y_B))] = E f(Z)` with `Y_B = e^{-H} |F_H ξ|^2`,
`z_H(y) = (log y - c_d H) / √(2 c_d H)`. -/
theorem integral_logTest_brownianSL (hd : 2 ≤ d)
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {ξ : Vec d} (hξ : vecNorm ξ = 1)
    {H : ℝ} (hH : 0 < H) {f : ℝ → ℝ} (hf : Continuous f) :
    let c : ℝ := 2 / ((d : ℝ) + 2)
    ∫ ω, logTest f (c * H) (Real.sqrt (2 * c * H))
      (Real.exp (-H) * vecNorm (matVecMul (MatrixChaos.brownianSL hG₀ H.toNNReal ω) ξ) ^ 2) ∂P₀ =
        ∫ x, f x ∂gaussianReal 0 1 := by
  intro c
  have hc : 0 < c := by positivity
  set σ := Real.sqrt (2 * c * H)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hσ2 : σ ^ 2 = 2 * c * H := Real.sq_sqrt (by positivity)
  have hξ1 : ξ ⬝ᵥ ξ = 1 := by
    have h := hξ
    rwa [IntermittentField.Corollaries.Moments.vecNorm_eq, MatrixChaos.euclidNorm,
      Real.sqrt_eq_one] at h
  have hL := (MatrixChaos.hasLaw_log_norm_brownianSL hd hG₀ hξ1 H.toNNReal).1
  set L : Ω₀ → ℝ :=
    fun ω ↦
    Real.log (MatrixChaos.euclidNorm (Matrix.mulVec (MatrixChaos.brownianSL hG₀ H.toNNReal ω) ξ))
    with hLdef
  have hvar : (gaussianReal (MatrixChaos.aHat d * H.toNNReal) (Real.toNNReal (MatrixChaos.bHat d *
    H.toNNReal))) =
      (gaussianReal 0 1).map fun x ↦ σ / 2 * x + (H - c * H) / 2 := by
    have h1 : (gaussianReal 0 1).map (fun x ↦ σ / 2 * x + (H - c * H) / 2) =
        ((gaussianReal 0 1).map (σ / 2 * ·)).map (· + (H - c * H) / 2) :=
      (Measure.map_map (measurable_add_const _) (measurable_const_mul _)).symm
    rw [h1, gaussianReal_map_const_mul, gaussianReal_map_add_const, MatrixChaos.aHat_eq hd,
      MatrixChaos.bHat_eq hd, Real.coe_toNNReal _ hH.le]
    congr 1
    · simp only [c]
      field_simp
      ring
    · rw [mul_one]
      ext
      rw [Real.coe_toNNReal _ (by positivity)]
      change _ = (σ / 2) ^ 2
      rw [div_pow, hσ2]
      simp only [c]
      field_simp
  have hne : ∀ᵐ ω ∂P₀, L ω ≠ 0 := by
    have hv : Real.toNNReal (MatrixChaos.bHat d * H.toNNReal) ≠ 0 := by
      rw [MatrixChaos.bHat_eq hd, Real.coe_toNNReal _ hH.le]
      exact (Real.toNNReal_pos.2 (by positivity)).ne'
    have := nullSingletonClass_gaussianReal (μ := MatrixChaos.aHat d * H.toNNReal) hv
    refine (hL.ae_iff (p :=
      fun x ↦ x ≠ 0) (measurableSet_setOfPred.1 (measurableSet_singleton (0 : ℝ)).compl)).2 ?_
    exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  let g (l : ℝ) : ℝ := Real.exp (2 * l - H) * f ((2 * l - H - c * H) / σ)
  have hg : Continuous g := by fun_prop
  calc _ = ∫ ω, g (L ω) ∂P₀ := by
        refine integral_congr_ae ?_
        filter_upwards [hne] with ω hω
        have h1 : vecNorm (matVecMul (MatrixChaos.brownianSL hG₀ H.toNNReal ω) ξ) =
          Real.exp (L ω) := by
          have h2 : MatrixChaos.euclidNorm (Matrix.mulVec (MatrixChaos.brownianSL hG₀ H.toNNReal ω)
            ξ) ≠ 0 := fun h ↦
            hω (by simp only [hLdef, h, Real.log_zero])
          have h3 : 0 ≤
            MatrixChaos.euclidNorm (Matrix.mulVec (MatrixChaos.brownianSL hG₀ H.toNNReal ω) ξ) :=
            Real.sqrt_nonneg _
          rw [hLdef, Real.exp_log (lt_of_le_of_ne h3 h2.symm),
            IntermittentField.Corollaries.Moments.vecNorm_eq]
          rfl
        have h2 : Real.exp (-H) * Real.exp (L ω) ^ 2 = Real.exp (2 * L ω - H) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        rw [h1, h2, logTest, Real.log_exp]
    _ = ∫ l, g l ∂(gaussianReal 0 1).map fun x ↦ σ / 2 * x + (H - c * H) / 2 := by
        rw [← hvar]
        exact hL.integral_comp hg.aestronglyMeasurable
    _ = ∫ x, g (σ / 2 * x + (H - c * H) / 2) ∂gaussianReal 0 1 :=
        integral_map (by fun_prop) hg.aestronglyMeasurable
    _ = ∫ x, Real.exp (σ * x - σ ^ 2 / 2) * f (x - σ) ∂gaussianReal 0 1 := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [g]
        congr 2
        · rw [hσ2]; ring
        · rw [div_eq_iff hσ.ne', sub_mul, ← sq, hσ2]; ring
    _ = _ := integral_tilt_gaussianReal f σ

end ScalarMultifractal.Typical.Fluctuations
