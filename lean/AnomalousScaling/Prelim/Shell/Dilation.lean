module

public import AnomalousScaling.Prelim.Shell.Solution
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Homogenization.Book.Ch01.Theorems.NormScaling

/-!
# Dilation of the forced Dirichlet solution

Pull back the zero-trace function and tests under a scalar dilation. The
same scalar factor multiplies both sides of the weak equation.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open scoped ENNReal Pointwise

namespace AnomalousScaling.Prelim.Shell

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem shell_quasiMeasurePreserving_dilation {r : ℝ} (hr : 0 < r)
    {U V : Set (Vec d)} (hV : V = r • U) :
    Measure.QuasiMeasurePreserving (fun x : Vec d ↦ r • x) (volume.restrict U) (volume.restrict V) :=
  ⟨measurable_const_smul r, by
    rw [map_smul_volume_restrict hr, ← hV]
    exact Measure.smul_absolutelyContinuous⟩

omit [NeZero d] in
private theorem shell_gradient_ofH10_ae {U : Set (Vec d)} (u : H10Function U) :
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function u)) =ᵐ[
        volume.restrict U] u.toH1Function.grad := by
  rw [ZeroTraceSobolev.gradient_ofH10Function]
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2,
    u.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂
  rw [h₁, h₂]
  rfl

private theorem exists_shell_zeroTrace_dilation {r : ℝ} (hr : 0 < r) (c : ℝ)
    {U V : Set (Vec d)} (hV : V = r • U)
    (hVc : IsOpenBoundedConvexDomain V) (w : ZeroTraceSobolev V) :
    ∃ v : ZeroTraceSobolev U, ∀ᵐ x ∂volume.restrict U,
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x =
        c • hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) (r • x) := by
  subst V
  obtain ⟨u, _, hu⟩ := ZeroTraceSobolev.exists_h10Function hVc w
  let v : H10Function U := (c / r) • u.unscale hr
  have hv (x : Vec d) : v.toH1Function.grad x = c • u.toH1Function.grad (r • x) := by
    change (c / r) • (u.toH1Function.unscale hr).grad x = _
    rw [H1Function.unscale_grad, smul_smul, div_mul_cancel₀ _ hr.ne']
  refine ⟨ZeroTraceSobolev.ofH10Function v, ?_⟩
  have h := shell_gradient_ofH10_ae u
  rw [ZeroTraceSobolev.gradient_ofH10Function, hu] at h
  filter_upwards [shell_gradient_ofH10_ae v,
    (shell_quasiMeasurePreserving_dilation (U := U) hr rfl).ae h] with x h₁ h₂
  rw [h₁, hv, h₂]

/-- Covariance of the gradient of AZ's zero-boundary identity-coefficient
solution under dilation and multiplication of its forcing. -/
theorem solutionGrad_id_dilation {r : ℝ} (hr : 0 < r) (c : ℝ)
    {U V : Set (Vec d)} (hV : V = r • U)
    (hUc : IsOpenBoundedConvexDomain U) (hVc : IsOpenBoundedConvexDomain V)
    (hUd : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hVd : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty)
    (aU : IsUniformlyElliptic U (fun _ ↦ 1)) (aV : IsUniformlyElliptic V (fun _ ↦ 1))
    (fU : VectorL2 U) (fV : VectorL2 V)
    (hf : ∀ᵐ x ∂volume.restrict U, fU x = c • fV (r • x)) :
    ∀ᵐ x ∂volume.restrict U, solutionGrad U hUd (fun _ ↦ 1) aU 0 fU x =
      c • solutionGrad V hVd (fun _ ↦ 1) aV 0 fV (r • x) := by
  have hOne : ∀ x : Vec d, matVecMul (1 : Mat d) x = x := Matrix.one_mulVec
  let w := solutionZeroTrace V hVd (fun _ ↦ 1) aV 0 fV
  obtain ⟨v, hgrad⟩ := exists_shell_zeroTrace_dilation hr c hV hVc w
  let DV := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)
  let DU := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)
  have heq : IsWeakSolution U (fun _ ↦ 1) 0 fU v := by
    intro φ
    have hu : U = r⁻¹ • V := by
      rw [hV, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    obtain ⟨ψ, hψ⟩ := exists_shell_zeroTrace_dilation (inv_pos.2 hr) 1 hu hUc φ
    have hψ' := (shell_quasiMeasurePreserving_dilation hr hV).ae hψ
    let P := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)
    let Q := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ)
    have htest := (eq_solution_iff V hVd (fun _ ↦ 1) aV 0 fV w).1 rfl ψ
    change (∫ x in V, vecDot (matVecMul (1 : Mat d) (0 + DV x)) (Q x)) =
      -(∫ x in V, vecDot (fV x) (Q x)) at htest
    simp only [zero_add, hOne] at htest
    have hint (F : Vec d → ℝ) :
        (∫ x in U, F (r • x)) = (r ^ d)⁻¹ * ∫ x in V, F x := by
      have hh := Book.Ch01.setIntegral_smul_set_eq_comp_smul_of_pos hr U F
      rw [← hV] at hh
      change (∫ x in V, F x) = r ^ d * (∫ x in U, F (r • x)) at hh
      rw [hh, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
    have hpair (F : Vec d → Vec d) (G : Vec d → Vec d)
        (hFG : ∀ᵐ x ∂volume.restrict U, F x = c • G (r • x)) :
        (∫ x in U, vecDot (F x) (P x)) =
          c * (r ^ d)⁻¹ * (∫ x in V, vecDot (G x) (Q x)) := by
      calc
        _ = ∫ x in U, c * vecDot (G (r • x)) (Q (r • x)) := by
          apply integral_congr_ae
          filter_upwards [hFG, hψ'] with x hx hq
          change Q (r • x) = (1 : ℝ) • P (r⁻¹ • r • x) at hq
          rw [one_smul, inv_smul_smul₀ hr.ne'] at hq
          rw [hx, hq, vecDot_smul_left]
        _ = _ := by
          rw [integral_const_mul, hint (fun x ↦ vecDot (G x) (Q x)), mul_assoc]
    change (∫ x in U, vecDot (matVecMul (1 : Mat d) (0 + DU x)) (P x)) =
      -(∫ x in U, vecDot (fU x) (P x))
    simp only [zero_add, hOne]
    rw [hpair DU DV hgrad, hpair fU fV hf, htest, mul_neg]
  have hv := (eq_solution_iff U hUd (fun _ ↦ 1) aU 0 fU v).2 heq
  filter_upwards [hgrad] with x hx
  simpa only [solutionGrad, zero_add, ← hv, w] using hx

end AnomalousScaling.Prelim.Shell
