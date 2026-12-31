module

public import LagrangianIntermittency.Similarity.Share.Gaussian
public import AnomalousScaling.Frozen.Defs.cellIndex
public import MatrixChaos.Frozen.hasLaw_log_norm_brownianSL
public import MatrixChaos.Frozen.aHat_eq
public import MatrixChaos.Frozen.bHat_eq
public import Mathlib.Probability.HasLaw

/-! # The limit law of the share (`04-similarity.tex:119-120`)

For a unit vector `ξ`, `ξ·(e^{-λ} F_λᵗ F_λ) ξ = e^{-λ}|F_λ ξ|²` has the law `lognormal (4bλ)`, since
`log|F_λ ξ| ~ 𝒩(aλ, bλ)` (`hasLaw_log_norm_brownianSL`) and `2a - 1 = -2b`, `b = 1/(d+2)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Homogenization MatrixChaos
open scoped NNReal

namespace LagrangianIntermittency.Share

variable {d : ℕ}

private theorem quad_eq (F : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (ξ : Fin d → ℝ) :
    ξ ⬝ᵥ ((c • (F.transpose * F)) *ᵥ ξ) = c * ((F *ᵥ ξ) ⬝ᵥ (F *ᵥ ξ)) := by
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, dotProduct_smul, smul_eq_mul, 
    dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem vecDot_quad_eq (F : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (ξ : Vec d) :
    vecDot ξ (matVecMul (c • (F.transpose * F)) ξ) = c * euclidNorm (F *ᵥ ξ) ^ 2 := by
  have h0 : 0 ≤ (F *ᵥ ξ) ⬝ᵥ (F *ᵥ ξ) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [euclidNorm, Real.sq_sqrt h0]
  exact quad_eq F c ξ

/-- `ξ·(e^{-λ} F_λᵗ F_λ) ξ` has the law `lognormal (4bλ)`. -/
theorem hasLaw_quad_brownianSL (hd : 2 ≤ d) {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {ξ : Vec d} (hξ : vecDot ξ ξ = 1) {lam : ℝ}
    (hlam : 0 < lam) :
    HasLaw (fun ω ↦ vecDot ξ (matVecMul (Real.exp (-lam) •
        ((brownianSL hG₀ lam.toNNReal ω).transpose * brownianSL hG₀ lam.toNNReal ω)) ξ))
      (lognormal (4 * (1 / ((d : ℝ) + 2) * lam)).toNNReal) P₀ := by
  have hd' : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hb : 0 < 1 / ((d : ℝ) + 2) * lam := by positivity
  have hcoe : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ hlam.le
  obtain ⟨hW, -⟩ := hasLaw_log_norm_brownianSL hd hG₀ hξ lam.toNNReal
  rw [hcoe, aHat_eq hd, bHat_eq hd] at hW
  have hv : (4 * (1 / ((d : ℝ) + 2) * lam)).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  have h2 := gaussianReal_const_add (gaussianReal_const_mul hW 2) (-lam)
  have h3 : HasLaw (fun ω ↦ -lam + 2 * Real.log (euclidNorm (brownianSL hG₀ lam.toNNReal ω *ᵥ ξ)))
      (gaussianReal (-((4 * (1 / ((d : ℝ) + 2) * lam)).toNNReal : ℝ) / 2)
        (4 * (1 / ((d : ℝ) + 2) * lam)).toNNReal) P₀ := by
    convert h2 using 2
    · rw [Real.coe_toNNReal _ (by positivity)]
      field_simp
      ring
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity : 0 ≤ 4 * (1 / ((d : ℝ) + 2) * lam)),
        Real.coe_toNNReal _ hb.le]
      ring
  have hne : ∀ᵐ ω ∂P₀, euclidNorm (brownianSL hG₀ lam.toNNReal ω *ᵥ ξ) ≠ 0 := by
    have hv0 : (1 / ((d : ℝ) + 2) * lam).toNNReal ≠ 0 := by
      rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hb
    have := nullSingletonClass_gaussianReal (μ := d / (2 * ((d : ℝ) + 2)) * lam) hv0
    have h0 := hW.measure_eq (p := (· = 0)) (measurableSet_singleton 0)
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (h0.trans (measure_singleton _))
    simp only [Set.mem_ofPred_eq, not_not] at hω
    simp [hω]
  refine (hasLaw_congr ?_).2 (HasLaw.comp (Y := Real.exp) ⟨Real.measurable_exp.aemeasurable, rfl⟩ h3)
  filter_upwards [hne] with ω hω
  have hpos : 0 < euclidNorm (brownianSL hG₀ lam.toNNReal ω *ᵥ ξ) :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hω)
  simp only [Function.comp_apply]
  rw [vecDot_quad_eq, Real.exp_add, mul_comm 2, Real.exp_mul, Real.exp_log hpos]
  norm_num

end LagrangianIntermittency.Share
