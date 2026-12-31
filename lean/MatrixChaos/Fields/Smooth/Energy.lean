module

public import MatrixChaos.Fields.Smooth.Kernel
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The common directional energy

The gradient covariance has a strictly positive energy on every unit vector.
The same normalization therefore applies to all directions.
-/

public section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace MatrixChaos.Fields.Smooth

variable {d : ℕ}

private noncomputable def hessianEnergy (v : FieldSpace d) : ℝ :=
  ∫ z, ‖fderiv ℝ radialGradient (-z) v‖ ^ 2

private theorem skewTensor_basis_energy (a : FieldSpace d) :
    (∑ i : Fin d, ‖skewTensor (EuclideanSpace.single i 1) a‖ ^ 2) =
      2 * ((d : ℝ) - 1) * ‖a‖ ^ 2 := by
  calc
    _ = ∑ i : Fin d, 2 * (‖a‖ ^ 2 - (a i) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      let b := EuclideanSpace.basisFun (Fin d) ℝ
      rw [← EuclideanSpace.basisFun_apply (Fin d) ℝ i]
      change ‖skewTensor (b i) a‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, skewTensor_inner, real_inner_self_eq_norm_sq (b i),
        real_inner_self_eq_norm_sq a, EuclideanSpace.basisFun_inner, EuclideanSpace.inner_basisFun_real]
      simp only [show ‖b i‖ = 1 from b.orthonormal.norm_eq_one i, one_mul, pow_two]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← EuclideanSpace.real_norm_sq_eq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem fieldKernel_energy_eq (v : FieldSpace d) :
    (∑ i : Fin d, ‖fderiv ℝ (fieldKernel (EuclideanSpace.single i 1)) 0 v‖ ^ 2) =
      2 * ((d : ℝ) - 1) * hessianEnergy v := by
  let D (i : Fin d) : FieldNoise d := fderiv ℝ (fieldKernel (EuclideanSpace.single i 1)) 0 v
  have he (i : Fin d) : (fun z => ⟪D i z, D i z⟫_ℝ) =ᵐ[volume]
      fun z => ‖skewTensor (EuclideanSpace.single i 1) (fderiv ℝ radialGradient (-z) v)‖ ^ 2 := by
    refine (fderiv_fieldKernel_ae (EuclideanSpace.single i 1) 0 v).mono fun z hz => ?_
    change D i z = _ at hz
    dsimp only at hz ⊢
    rw [hz, zero_sub, real_inner_self_eq_norm_sq]
  change (∑ i, ‖D i‖ ^ 2) = _
  simp_rw [← real_inner_self_eq_norm_sq]
  calc
    _ = ∑ i : Fin d, ∫ z, ‖skewTensor (EuclideanSpace.single i 1)
        (fderiv ℝ radialGradient (-z) v)‖ ^ 2 := by
      exact Finset.sum_congr rfl fun i _ => (L2.inner_def _ _).trans (integral_congr_ae (he i))
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ => (L2.integrable_inner (D i) (D i)).congr (he i))]
      simp_rw [skewTensor_basis_energy]
      rw [integral_const_mul, hessianEnergy]

private theorem hessianEnergy_rotate (U : FieldSpace d ≃ₗᵢ[ℝ] FieldSpace d) (v : FieldSpace d) :
    hessianEnergy (U v) = hessianEnergy v := by
  unfold hessianEnergy
  conv_lhs => rw [← U.measurePreserving.integral_comp
    U.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  simp only [← map_neg U, fderiv_radialGradient_rotate, U.norm_map]

private theorem hessianEnergy_pos {v : FieldSpace d} (hv : v ≠ 0) : 0 < hessianEnergy v := by
  have hs : HasCompactSupport (radialGradient (d := d)) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) radialGradient_support
  have hc : HasCompactSupport (fun z : FieldSpace d => fderiv ℝ radialGradient (-z) v) :=
    (hs.fderiv_apply ℝ v).comp_homeomorph (Homeomorph.neg _)
  have hnorm : HasCompactSupport (fun z : FieldSpace d => ‖fderiv ℝ radialGradient (-z) v‖ ^ 2) :=
    hc.comp_left (g := fun w : FieldSpace d => ‖w‖ ^ 2) (by simp)
  have hcont : Continuous fun z : FieldSpace d => ‖fderiv ℝ radialGradient (-z) v‖ ^ 2 :=
    (((contDiff_radialGradient.continuous_fderiv (by simp)).comp continuous_neg).clm_apply
      continuous_const).norm.pow _
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := 0)
    hnorm (fun z => sq_nonneg _) (by
      rw [neg_zero, fderiv_radialGradient_zero, norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact pow_ne_zero _ (mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hv)))

/-- The directional kernel energy is positive and constant on the unit sphere. -/
theorem exists_fieldKernel_directional_energy (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : FieldSpace d, ‖v‖ = 1 →
      (∑ i : Fin d, ‖fderiv ℝ (fieldKernel (EuclideanSpace.single i 1)) 0 v‖ ^ 2) = c := by
  let e : FieldSpace d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hen : ‖e‖ = 1 := by simp [e]
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at hen; norm_num at hen
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  refine ⟨2 * ((d : ℝ) - 1) * hessianEnergy e,
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hd')) (hessianEnergy_pos he0), fun v hv => ?_⟩
  let U := Submodule.reflection (ℝ ∙ (v - e))ᗮ
  have hU : U v = e := Submodule.reflection_sub (hv.trans hen.symm)
  rw [fieldKernel_energy_eq, ← hU, hessianEnergy_rotate]

end MatrixChaos.Fields.Smooth
