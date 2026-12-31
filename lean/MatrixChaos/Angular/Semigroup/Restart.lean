module

public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.chatAExp
public import MatrixChaos.Frozen.Defs.euclidNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Frozen.det_brownianSL
import MatrixChaos.Frozen.exists_isContinuousVersion_brownianSL
import MatrixChaos.Frozen.hasLaw_log_norm_brownianSL
import MatrixChaos.Frozen.identDistrib_mul_brownianSL
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Prod

/-! # Fixed-time restart and radial moments for Brownian motion on `SL(d)` -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- At each fixed time, `𝐅_t` preserves nonzero vectors almost surely. -/
theorem ae_mulVec_ne_zero_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (t : ℝ≥0) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) : ∀ᵐ ω ∂P, brownianSL hG t ω *ᵥ ξ ≠ 0 := by
  obtain ⟨Y, hY⟩ := exists_isContinuousVersion_brownianSL hG
  filter_upwards [det_brownianSL hd hG hY, hY.2.2 t] with ω hdet hEq
  rw [← hEq]
  have hunit : IsUnit (Y t ω).det := by rw [hdet t]; exact isUnit_one
  intro hzero
  apply hξ
  exact mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hunit)
    (hzero.trans (mulVec_zero _).symm)

/-- The radial moments at a nonzero vector follow by scaling the unit-vector law. -/
theorem integral_euclidNorm_mulVec_brownianSL_rpow (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (t : ℝ≥0) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) (p : ℝ) :
    Integrable (fun ω => euclidNorm (brownianSL hG t ω *ᵥ ξ) ^ p) P ∧
      ∫ ω, euclidNorm (brownianSL hG t ω *ᵥ ξ) ^ p ∂P = Real.exp (chatAExp d p * t) * euclidNorm ξ ^ p := by
  let r := euclidNorm ξ
  have hdot : 0 < ξ ⬝ᵥ ξ := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i))
    exact fun h => hξ (dotProduct_self_eq_zero.mp h.symm)
  have hr : 0 < r := Real.sqrt_pos.2 hdot
  let e : Fin d → ℝ := r⁻¹ • ξ
  have he : e ⬝ᵥ e = 1 := by
    have hrsq : r * r = ξ ⬝ᵥ ξ := Real.mul_self_sqrt hdot.le
    change (r⁻¹ • ξ) ⬝ᵥ (r⁻¹ • ξ) = 1
    rw [smul_dotProduct, dotProduct_smul, ← hrsq, smul_eq_mul, smul_eq_mul]
    rw [← mul_assoc r⁻¹ r r, inv_mul_cancel₀ hr.ne', one_mul, inv_mul_cancel₀ hr.ne']
  have hξe : r • e = ξ := by
    change r • (r⁻¹ • ξ) = ξ
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hpow (ω : Ω) : euclidNorm (brownianSL hG t ω *ᵥ ξ) ^ p =
      r ^ p * euclidNorm (brownianSL hG t ω *ᵥ e) ^ p := by
    let v := brownianSL hG t ω *ᵥ e
    rw [← hξe, mulVec_smul]
    change euclidNorm (r • v) ^ p = r ^ p * euclidNorm v ^ p
    have hscale : euclidNorm (r • v) = r * euclidNorm v := by
      unfold euclidNorm
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.sqrt_mul (mul_self_nonneg r), Real.sqrt_mul_self hr.le]
    rw [hscale]
    exact Real.mul_rpow hr.le (show 0 ≤ euclidNorm v from Real.sqrt_nonneg _)
  obtain ⟨hI, hE⟩ := (hasLaw_log_norm_brownianSL hd hG he t).2 p
  simp_rw [hpow]
  exact ⟨hI.const_mul _, by rw [integral_const_mul, hE, mul_comm]⟩

/-- Restart at a fixed time: `E f(𝐅_{t+s} ξ) = E[(T_t f)(𝐅_s ξ)]`, `T_t f(y) := E f(𝐅_t y)`. -/
theorem integral_comp_mulVec_brownianSL_add (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) {p C : ℝ}
    (hfC : ∀ y, y ≠ 0 → |f y| ≤ C * euclidNorm y ^ p) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) (s t : ℝ≥0) :
    Integrable (fun ω => f (brownianSL hG (t + s) ω *ᵥ ξ)) P ∧
      Integrable (fun ω => ∫ ω', f (brownianSL hG t ω' *ᵥ (brownianSL hG s ω *ᵥ ξ)) ∂P) P ∧
      ∫ ω, f (brownianSL hG (t + s) ω *ᵥ ξ) ∂P =
        ∫ ω, (∫ ω', f (brownianSL hG t ω' *ᵥ (brownianSL hG s ω *ᵥ ξ)) ∂P) ∂P := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hm : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => f (A *ᵥ ξ)) :=
    hf.comp (continuous_id.matrix_mulVec continuous_const).measurable
  have hI : Integrable (fun ω => f (brownianSL hG (t + s) ω *ᵥ ξ)) P := by
    refine ((integral_euclidNorm_mulVec_brownianSL_rpow hd hG (t + s) hξ p).1.const_mul C).mono'
      (hm.comp (brownianSL hG (t + s)).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_mulVec_ne_zero_brownianSL hd hG (t + s) hξ] with ω hω
    simpa only [Real.norm_eq_abs] using hfC _ hω
  have ht := (brownianSL hG t).measurable
  have hs := (brownianSL hG s).measurable
  have hfst : IdentDistrib (fun ω : Ω × Ω => brownianSL hG t ω.1)
      (brownianSL hG t) (P.prod P) P := by
    refine ⟨(ht.comp measurable_fst).aemeasurable, ht.aemeasurable, ?_⟩
    exact (Measure.map_map ht measurable_fst).symm.trans
      (congrArg (Measure.map (brownianSL hG t)) measurePreserving_fst.map_eq)
  have hsnd : IdentDistrib (fun ω : Ω × Ω => brownianSL hG s ω.2)
      (brownianSL hG s) (P.prod P) P := by
    refine ⟨(hs.comp measurable_snd).aemeasurable, hs.aemeasurable, ?_⟩
    exact (Measure.map_map hs measurable_snd).symm.trans
      (congrArg (Measure.map (brownianSL hG s)) measurePreserving_snd.map_eq)
  let g (ω : Ω × Ω) := f (brownianSL hG t ω.1 *ᵥ (brownianSL hG s ω.2 *ᵥ ξ))
  have hlaw : IdentDistrib g (fun ω => f (brownianSL hG (t + s) ω *ᵥ ξ)) (P.prod P) P := by
    simpa only [g, Function.comp_def, mulVec_mulVec] using
      (identDistrib_mul_brownianSL hd hG t s hfst hsnd (indepFun_prod ht hs)).comp hm
  have hg := hlaw.symm.integrable_snd hI
  exact ⟨hI, hg.integral_prod_right, hlaw.integral_eq.symm.trans (integral_prod_symm g hg)⟩

end MatrixChaos
