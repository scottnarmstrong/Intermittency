module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Corollaries.Moments.Tree
import MatrixChaos.Angular.Semigroup.Restart
import MatrixChaos.Frozen.aHat_eq
import MatrixChaos.Frozen.bHat_eq
import MatrixChaos.Frozen.chatAExp_eq
import MatrixChaos.Frozen.hasLaw_log_norm_brownianSL

/-!
# The vector `F_λ ξ` of the Brownian motion on `SL(d)`

`sections/11-law.tex:77–81`, for a unit vector `ξ`: the moments `𝔼|F_λ ξ|^p = e^{A_d(p) λ}` and the
law of `e^{−λ}|F_λ ξ|²`. That `F_λ ξ ≠ 0` almost surely is
`MatrixChaos.ae_mulVec_ne_zero_brownianSL` (`F *ᵥ ξ` is `matVecMul F ξ` by definition; ascribe the
`matVecMul` form before using it as the hypothesis of `llmix_lintegral_beta`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling Matrix
open scoped NNReal ENNReal

namespace LagrangianIntermittency.PathLaw

open IntermittentField.Corollaries.Moments (vecNorm_eq euclid_self)

variable {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Mat d}

/-- `ω₀ ↦ F_t(ω₀) ξ` is measurable. -/
theorem llmix_measurable_matVecMul (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (t : ℝ≥0) (ξ : Vec d) :
    Measurable (fun ω₀ ↦ matVecMul (MatrixChaos.brownianSL hG₀ t ω₀) ξ) := by
  have h : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ matVecMul A ξ) := by
    refine continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact (continuous_id.matrix_elem i j).mul continuous_const
  exact (h.comp_stronglyMeasurable (MatrixChaos.brownianSL hG₀ t).stronglyMeasurable).measurable

private theorem vecNorm_matVecMul_pos (hd : 2 ≤ d)
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (t : ℝ≥0) {ξ : Vec d}
    (hξ : Book.Ch02.vecNorm ξ = 1) :
    ∀ᵐ ω₀ ∂P₀, 0 < Book.Ch02.vecNorm (matVecMul (MatrixChaos.brownianSL hG₀ t ω₀) ξ) := by
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp [Book.Ch02.vecNorm] at hξ
  filter_upwards [MatrixChaos.ae_mulVec_ne_zero_brownianSL hd hG₀ t hξ0] with ω₀ h
  refine (Book.Ch02.vecNorm_nonneg _).lt_of_ne' fun h0 ↦ h ?_
  change matVecMul (MatrixChaos.brownianSL hG₀ t ω₀) ξ = 0
  simpa [Book.Ch02.vecNorm] using h0

/-- `𝔼|F_t ξ|^p = e^{A_d(p) t}` for every real `p` and unit `ξ`, as a lower integral (so that the
finiteness of the moment is part of the statement); *Matrix multiplicative chaos*, Proposition
2.6(2). -/
theorem llmix_lintegral_vecNorm_rpow (hd : 2 ≤ d)
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (t : ℝ≥0) {ξ : Vec d}
    (hξ : Book.Ch02.vecNorm ξ = 1) (p : ℝ) :
    ∫⁻ ω₀, ENNReal.ofReal
        (Book.Ch02.vecNorm (matVecMul (MatrixChaos.brownianSL hG₀ t ω₀) ξ)) ^ p ∂P₀ =
      ENNReal.ofReal (Real.exp (growthExponent d p * t)) := by
  have h := (MatrixChaos.hasLaw_log_norm_brownianSL hd hG₀ (euclid_self ξ hξ) t).2 p
  have hA : MatrixChaos.chatAExp d p = growthExponent d p := MatrixChaos.chatAExp_eq hd p
  simp only [show ∀ (A : Mat d), MatrixChaos.euclidNorm (A *ᵥ ξ) =
      Book.Ch02.vecNorm (matVecMul A ξ) from fun A ↦ (vecNorm_eq _).symm, hA] at h
  rw [← h.2, ofReal_integral_eq_lintegral_ofReal h.1
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _)]
  refine lintegral_congr_ae ?_
  filter_upwards [vecNorm_matVecMul_pos hd hG₀ t hξ] with ω₀ h0
  exact ENNReal.ofReal_rpow_of_pos h0

/-- The law of `e^{−λ}|F_λ ξ|²` is that of `exp(2√b N − 2bλ)`, `N` centred Gaussian of variance `λ`,
`b = 1/(d+2)` (the fourth conjunct of Corollary 3.19(a), `11-law.tex:79`). -/
theorem llmix_map_exp_neg_mul_vecNormSq (hd : 2 ≤ d)
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {lam : ℝ} (hlam : 0 ≤ lam)
    {ξ : Vec d} (hξ : Book.Ch02.vecNorm ξ = 1) :
    P₀.map (fun ω₀ ↦ Real.exp (-lam) *
        vecNormSq (matVecMul (MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀) ξ)) =
      (gaussianReal 0 lam.toNNReal).map (fun z ↦
        Real.exp (2 * Real.sqrt (1 / ((d : ℝ) + 2)) * z - 2 * (1 / ((d : ℝ) + 2)) * lam)) := by
  set b : ℝ := 1 / ((d : ℝ) + 2) with hb
  have hb0 : 0 ≤ b := by positivity
  have h := (MatrixChaos.hasLaw_log_norm_brownianSL hd hG₀ (euclid_self ξ hξ)
    lam.toNNReal).1
  have hbhat : MatrixChaos.bHat d = b := MatrixChaos.bHat_eq hd
  have hahat : MatrixChaos.aHat d = 1 / 2 - b := by
    rw [MatrixChaos.aHat_eq hd, hb]
    field_simp
    ring
  simp only [show ∀ (A : Mat d), MatrixChaos.euclidNorm (A *ᵥ ξ) =
      Book.Ch02.vecNorm (matVecMul A ξ) from fun A ↦ (vecNorm_eq _).symm, hbhat, hahat, Real.coe_toNNReal lam hlam] at h
  have hae : (fun ω₀ ↦ Real.exp (-lam) *
        vecNormSq (matVecMul (MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀) ξ)) =ᵐ[P₀]
      (fun x ↦ Real.exp (2 * x - lam)) ∘ fun ω₀ ↦ Real.log
        (Book.Ch02.vecNorm (matVecMul (MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀) ξ)) := by
    filter_upwards [vecNorm_matVecMul_pos hd hG₀ lam.toNNReal hξ] with ω₀ h0
    rw [Function.comp_apply, ← Book.Ch02.vecNorm_sq_eq_vecNormSq, sub_eq_neg_add, Real.exp_add,
      two_mul, Real.exp_add, Real.exp_log h0, sq]
  have hgauss : (gaussianReal ((1 / 2 - b) * lam) (b * lam).toNNReal).map (fun x ↦ 2 * x - lam) =
      (gaussianReal 0 lam.toNNReal).map (fun z ↦ 2 * Real.sqrt b * z - 2 * b * lam) := by
    have h1 : (fun x : ℝ ↦ 2 * x - lam) = (fun y ↦ y - lam) ∘ (2 * ·) := rfl
    have h2 : (fun z : ℝ ↦ 2 * Real.sqrt b * z - 2 * b * lam) =
        (fun y ↦ y - 2 * b * lam) ∘ (2 * Real.sqrt b * ·) := rfl
    rw [h1, h2, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_mul, gaussianReal_map_sub_const, gaussianReal_map_sub_const]
    congr 1
    · ring
    · apply NNReal.eq
      push_cast
      rw [Real.coe_toNNReal _ (mul_nonneg hb0 hlam), Real.coe_toNNReal _ hlam, mul_pow,
        Real.sq_sqrt hb0]
      ring
  rw [Measure.map_congr hae, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) h.aemeasurable,
    h.map_eq]
  have h3 : (fun x : ℝ ↦ Real.exp (2 * x - lam)) = Real.exp ∘ (fun x ↦ 2 * x - lam) := rfl
  have h4 : (fun z : ℝ ↦ Real.exp (2 * Real.sqrt b * z - 2 * b * lam)) =
      Real.exp ∘ (fun z ↦ 2 * Real.sqrt b * z - 2 * b * lam) := rfl
  rw [h3, h4, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), hgauss]

end LagrangianIntermittency.PathLaw
