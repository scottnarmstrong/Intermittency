module

public import AnomalousScaling.Exports.HarmonicP3

/-! # `C¹(D)` functions have their classical gradient as weak gradient on `D`

For `f` that is `C¹` on the open cube `D = cube 0 0` (no condition at the boundary), the weak partial
derivative of `f` on `D` is `∂_i f`, tested against `C_c^∞(D)`: the integrations by parts are done
against `φ` of compact support in `D`, where `f` is differentiable. Used by `srh10_mem`.
-/

public section

open MeasureTheory Homogenization

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- A function continuous on the open set `U` times a continuous function compactly supported in `U`
is integrable. -/
theorem srh10_integrable_mul {U : Set (Vec d)} (hU : IsOpen U) {u v : Vec d → ℝ}
    (hu : ContinuousOn u U) (hv : Continuous v) (hvc : HasCompactSupport v) (hvs : tsupport v ⊆ U) :
    Integrable (fun x ↦ u x * v x) :=
  ((hu.mul hv.continuousOn).continuous_of_tsupport_subset hU
    (tsupport_mul_subset_right.trans hvs)).integrable_of_hasCompactSupport hvc.mul_left

/-- A function `C¹` on the open set `U` has `∂_i f` as weak partial derivative on `U`. -/
theorem srh10_hasWeakPartialDerivOn {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (i : Fin d) :
    HasWeakPartialDerivOn U i f (fun x ↦ fderiv ℝ f x (basisVec i)) := by
  intro φ hφ hc hsub
  have hcont : ContinuousOn f U := hf.continuousOn
  have hdcont : ContinuousOn (fun x ↦ fderiv ℝ f x (basisVec i)) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdφ : Continuous (fun x ↦ fderiv ℝ φ x (basisVec i)) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK : tsupport φ ⊆ U := hsub
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := φ)
    (v := basisVec i)
    (srh10_integrable_mul hU hdcont hφ.continuous hc hK)
    (srh10_integrable_mul hU hcont hdφ (hc.fderiv_apply (𝕜 := ℝ) _)
      ((tsupport_fderiv_apply_subset ℝ _).trans hK))
    (srh10_integrable_mul hU hcont hφ.continuous hc hK)
    (fun x hx ↦ (hf.contDiffAt (hU.mem_nhds (hK hx))).differentiableAt one_ne_zero)
    (fun x _ ↦ hφ1.differentiable one_ne_zero x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact key
  · exact fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hK h)]
  · exact fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hK h)]

end

end IntermittentField
