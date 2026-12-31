module

public import IntermittentField.Exponents.Replacement.Identity

/-!
# Cutoff identities for the cross term of the annulus decoupling

The two tests of Step 7.3 in the proof of Theorem 3.19 (`sections/12-order.tex:420`): a solution in the local
cube is tested with `η (f - c)`, and the difference of two solutions with the same boundary values with
`(1 - η) w + c η`.
-/

public section

open MeasureTheory Homogenization IntermittentField
open AnomalousScaling (IsUniformlyElliptic)
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The flux of a gradient against the cutoff gradient, weighted by a shifted function, is integrable. -/
theorem qordAnnulus_integrable_flux {D : Set (Vec d)} [IsFiniteMeasure (volume.restrict D)]
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    {a : CoeffField d} (ha : IsUniformlyElliptic D a) (f g : H1Function D) (c : ℝ) :
    Integrable (fun p ↦ vecDot (exreplGrad η p) (matVecMul (a p) (f.grad p)) * (g p - c))
      (volume.restrict D) := by
  have h := exrepl_integrable_weighted (exreplGrad_memLp hη hηc ⊤ (volume.restrict D))
    (g.memL2.sub (memLp_const c)) (exrepl_memLp_flux ha f)
  refine h.congr (.of_forall fun p ↦ ?_)
  beta_reduce
  rw [vecDot_smul_right, mul_comm]
  rfl

/-- Testing the equation of `f` with `η (f - c)`. -/
theorem qordAnnulus_test_inside {D : Set (Vec d)} (hD : IsOpenBoundedConvexDomain D)
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) (hηD : tsupport η ⊆ D)
    {a : CoeffField d} (ha : IsUniformlyElliptic D a) {ν : ℝ}
    (hsym : ∀ᵐ p ∂volume.restrict D, symmPart (a p) = ν • (1 : Mat d))
    {f : H1Function D} (hf : IsDivFormWeakSolutionOn a D f 0) (c : ℝ) :
    Integrable (fun p ↦ η p * (ν * vecNormSq (f.grad p))) (volume.restrict D) ∧
    ∫ p in D, η p * (ν * vecNormSq (f.grad p)) =
      -∫ p in D, vecDot (exreplGrad η p) (matVecMul (a p) (f.grad p)) * (f p - c) := by
  have hfin : IsFiniteMeasure (volume.restrict D) := hD.isBoundedDomain.isFiniteMeasure_restrict_volume
  let ψ : H10Function D := H10Function.ofContDiff hD.isOpen (contDiff_const.mul hη : ContDiff ℝ (⊤ : ℕ∞)
    fun p ↦ c * η p) hηc.mul_left ((tsupport_mul_subset_right (f := fun _ ↦ c)).trans hηD)
  let φ : H1Function D := f.mulContDiffHasCompactSupport hη hηc - ψ.toH1Function
  have hφ : MemH10 D φ.toFun := by
    simpa only [φ, H1Function.sub_toFun, H1Function.mulContDiffHasCompactSupport_toFun] using
      memH10_sub (memH10_mul_of_contDiff_hasCompactSupport hD hη hηc hηD ⟨f, rfl⟩) ψ.memH10
  have hgrad (p : Vec d) : φ.grad p = η p • f.grad p + (f p - c) • exreplGrad η p := by
    have hψ : ψ.toH1Function.grad p = c • exreplGrad η p := exreplGrad_const_mul hη c p
    simp only [φ, H1Function.sub_grad, hψ, H1Function.mulContDiffHasCompactSupport_grad]
    funext j
    simp only [exreplGrad, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h0 := exrepl_weak_test hD.isOpen hf φ hφ
  have hY := qordAnnulus_integrable_flux hη hηc ha f f c
  have hT := exrepl_integrable_dot (exrepl_memLp_flux ha f) φ.grad_memVectorL2
  have hae : (fun p ↦ vecDot (matVecMul (a p) (f.grad p)) (φ.grad p) -
      vecDot (exreplGrad η p) (matVecMul (a p) (f.grad p)) * (f p - c)) =ᵐ[volume.restrict D]
      fun p ↦ η p * (ν * vecNormSq (f.grad p)) := by
    filter_upwards [hsym] with p hp
    rw [hgrad, vecDot_add_right, vecDot_smul_right, vecDot_smul_right, vecDot_comm _ (f.grad p),
      exrepl_quad hp, vecDot_comm _ (exreplGrad η p)]
    change _ = η p * (ν * vecDot (f.grad p) (f.grad p))
    ring
  refine ⟨(hT.sub hY).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_sub hT hY, h0, zero_sub]

/-- Testing the equations of `u` and `v` with `(1 - η) w + c η`, where `w = u - v` has zero trace and the
two fields agree where `η` is not one. -/
theorem qordAnnulus_test_outside {D O : Set (Vec d)} (hD : IsOpenBoundedConvexDomain D) (hO : IsOpen O)
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) (hηD : tsupport η ⊆ D)
    (hηO : ∀ p ∈ O, η p = 1) {a a' : CoeffField d} (ha : IsUniformlyElliptic D a) {ν : ℝ}
    (hsym : ∀ᵐ p ∂volume.restrict D, symmPart (a p) = ν • (1 : Mat d))
    (hag : ∀ᵐ p ∂volume.restrict D, p ∉ O → a p = a' p) {u v : H1Function D}
    (hu : IsDivFormWeakSolutionOn a D u 0) (hv : IsDivFormWeakSolutionOn a' D v 0)
    (hw : ∃ w : H10Function D, w.toH1Function = u - v) (c : ℝ) :
    Integrable (fun p ↦ (1 - η p) * (ν * vecNormSq ((u - v).grad p))) (volume.restrict D) ∧
    ∫ p in D, (1 - η p) * (ν * vecNormSq ((u - v).grad p)) =
      ∫ p in D, vecDot (exreplGrad η p) (matVecMul (a p) ((u - v).grad p)) * ((u - v) p - c) := by
  have hfin : IsFiniteMeasure (volume.restrict D) := hD.isBoundedDomain.isFiniteMeasure_restrict_volume
  obtain ⟨w, hw⟩ := hw
  let z := u - v
  let ψ : H10Function D := H10Function.ofContDiff hD.isOpen (contDiff_const.mul hη : ContDiff ℝ (⊤ : ℕ∞)
    fun p ↦ c * η p) hηc.mul_left ((tsupport_mul_subset_right (f := fun _ ↦ c)).trans hηD)
  let φ : H1Function D := z - z.mulContDiffHasCompactSupport hη hηc + ψ.toH1Function
  have hz : MemH10 D z.toFun := by
    rw [show z = w.toH1Function from hw.symm]
    exact w.memH10
  have hφ : MemH10 D φ.toFun := by
    simpa only [φ, H1Function.add_toFun, H1Function.sub_toFun,
      H1Function.mulContDiffHasCompactSupport_toFun] using
      memH10_add (memH10_sub hz (memH10_mul_of_contDiff_hasCompactSupport hD hη hηc hηD ⟨z, rfl⟩)) ψ.memH10
  have hgrad (p : Vec d) : φ.grad p = (1 - η p) • z.grad p - (z p - c) • exreplGrad η p := by
    have hψ : ψ.toH1Function.grad p = c • exreplGrad η p := exreplGrad_const_mul hη c p
    simp only [φ, H1Function.add_grad, H1Function.sub_grad, hψ,
      H1Function.mulContDiffHasCompactSupport_grad]
    funext j
    simp only [exreplGrad, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hu0 := exrepl_weak_test hD.isOpen hu φ hφ
  have hv0 : ∫ p in D, vecDot (matVecMul (a p) (v.grad p)) (φ.grad p) = 0 := by
    rw [← exrepl_weak_test hD.isOpen hv φ hφ]
    refine integral_congr_ae (hag.mono fun p hp ↦ ?_)
    beta_reduce
    by_cases hpO : p ∈ O
    · rw [hgrad, hηO p hpO, exreplGrad_eq_zero hO hηO hpO, sub_self, zero_smul, smul_zero, sub_zero,
        vecDot_zero_right, vecDot_zero_right]
    · rw [hp hpO]
  have hTu := exrepl_integrable_dot (exrepl_memLp_flux ha u) φ.grad_memVectorL2
  have hTv := exrepl_integrable_dot (exrepl_memLp_flux ha v) φ.grad_memVectorL2
  have hY := qordAnnulus_integrable_flux hη hηc ha z z c
  have hae : (fun p ↦ vecDot (matVecMul (a p) (u.grad p)) (φ.grad p) -
      vecDot (matVecMul (a p) (v.grad p)) (φ.grad p) +
      vecDot (exreplGrad η p) (matVecMul (a p) (z.grad p)) * (z p - c)) =ᵐ[volume.restrict D]
      fun p ↦ (1 - η p) * (ν * vecNormSq (z.grad p)) := by
    filter_upwards [hsym] with p hp
    have hflux : matVecMul (a p) (u.grad p) = matVecMul (a p) (z.grad p) + matVecMul (a p) (v.grad p) := by
      rw [← matVecMul_add]
      simp only [z, H1Function.sub_grad, sub_add_cancel]
    rw [hflux, vecDot_add_left, add_sub_cancel_right, hgrad, sub_eq_add_neg, vecDot_add_right,
      vecDot_neg_right, vecDot_smul_right, vecDot_smul_right, vecDot_comm _ (z.grad p),
      exrepl_quad hp, vecDot_comm _ (exreplGrad η p)]
    change _ = (1 - η p) * (ν * vecDot (z.grad p) (z.grad p))
    ring
  refine ⟨((hTu.sub hTv).add hY).congr hae, ?_⟩
  have hT0 := integral_sub hTu hTv
  rw [hu0, hv0, sub_zero] at hT0
  exact (integral_congr_ae hae).symm.trans
    ((integral_add (hTu.sub hTv) hY).trans ((congrArg (· + _) hT0).trans (zero_add _)))

end QuenchedIntermittency
