module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Derivative of the radial power map -/

public section

open Filter Asymptotics
open scoped Topology

namespace AZCondensed.Slopes

/-- Section 8.1 (radial derivative). The radial power map is differentiable and its derivative is
bounded in operator norm. -/
theorem norm_fderiv_radial_rpow_smul_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 ≤ p) (v : E) :
    DifferentiableAt ℝ (fun x : E ↦ ‖x‖ ^ (p - 2) • x) v ∧
    ‖fderiv ℝ (fun x : E ↦ ‖x‖ ^ (p - 2) • x) v‖ ≤ (p - 1) * ‖v‖ ^ (p - 2) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [sub_self, Real.rpow_zero, one_smul, show (2 : ℝ) - 1 = 1 by norm_num, mul_one]
    change DifferentiableAt ℝ id v ∧ ‖fderiv ℝ id v‖ ≤ 1
    rw [fderiv_id]
    exact ⟨differentiableAt_id, ContinuousLinearMap.norm_id_le⟩
  by_cases hv : v = 0
  · subst v
    have hc : ContinuousAt (fun x : E ↦ ‖x‖ ^ (p - 2)) 0 :=
      continuousAt_id.norm.rpow_const (Or.inr (sub_nonneg.mpr hp.le))
    have ht : Tendsto (fun x : E ↦ ‖x‖ ^ (p - 2)) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero, Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using hc.tendsto
    have hsmall := (isLittleO_const_iff (c := (1 : ℝ)) one_ne_zero).2 ht
    have hderiv : HasFDerivAt (fun x : E ↦ ‖x‖ ^ (p - 2) • x) (0 : E →L[ℝ] E) 0 := by
      apply HasFDerivAt.of_isLittleO
      simpa only [smul_zero, sub_zero, zero_apply, one_smul] using
        hsmall.smul_isBigO (isBigO_refl (fun x : E ↦ x) (𝓝 0))
    refine ⟨hderiv.differentiableAt, ?_⟩
    rw [hderiv.fderiv, norm_zero]
    exact mul_nonneg (by linarith only [hp]) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnorm : DifferentiableAt ℝ (fun x : E ↦ ‖x‖) v :=
      (contDiffAt_norm ℝ (n := 1) hv).differentiableAt (by simp)
    have hscalar := hnorm.hasFDerivAt.rpow_const (p := p - 2) (Or.inl hn.ne')
    have hradial := hscalar.smul (hasFDerivAt_id v)
    change HasFDerivAt (fun x : E ↦ ‖x‖ ^ (p - 2) • x) _ v at hradial
    refine ⟨hradial.differentiableAt, ?_⟩
    rw [hradial.fderiv]
    have hnorm_le : ‖fderiv ℝ (fun x : E ↦ ‖x‖) v‖ ≤ 1 :=
      NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ (x₀ := v) lipschitzWith_one_norm
    have hnonneg : 0 ≤ (p - 2) * ‖v‖ ^ (p - 2 - 1) := by positivity
    calc
      _ ≤ ‖‖v‖ ^ (p - 2) • ContinuousLinearMap.id ℝ E‖ +
          ‖(((p - 2) * ‖v‖ ^ (p - 2 - 1)) •
            fderiv ℝ (fun x : E ↦ ‖x‖) v).smulRight v‖ := norm_add_le _ _
      _ ≤ ‖v‖ ^ (p - 2) * 1 + ((p - 2) * ‖v‖ ^ (p - 2 - 1)) * 1 * ‖v‖ := by
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg v) _), Real.norm_of_nonneg hnonneg]
        gcongr
        exact ContinuousLinearMap.norm_id_le
      _ = (p - 1) * ‖v‖ ^ (p - 2) := by
        rw [mul_one, mul_one, mul_assoc, ← Real.rpow_add_one hn.ne',
          sub_add_cancel]
        ring

end AZCondensed.Slopes
