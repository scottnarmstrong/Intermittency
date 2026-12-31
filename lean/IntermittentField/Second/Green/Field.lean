module

public import SpontaneousStochasticity.Newton.NewtonianField
public import IntermittentField.Second.Green.Curl
import IntermittentField.Inviscid.SSPort.Newton.Divergence
import Mathlib.MeasureTheory.Group.Integral
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The Newtonian field of a bounded load is curl free

`sections/10-second.tex:69`. SS proves the distributional divergence of `newtonField z a b`
(`newton_field_weak_divergence`); the companion statement used for Lemma 13.2(i) is that its distributional
curl vanishes: for `φ ∈ C¹_c` supported in the cube, `∫_Q (F_i ∂_jφ - F_j ∂_iφ) = 0`. It follows from
`sgcurl_kernel` and Fubini.
-/

public section

open MeasureTheory SpontaneousStochasticity SpontaneousStochasticity.Newton Homogenization WithLp Function
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} {z : Vec d} {a : ℝ} {b : Vec d → ℝ}

/-- `u ↦ u_i e_j - u_j e_i`, from `ℝ^d` with the Euclidean norm to `Vec d`. -/
private noncomputable def sgfA (i j : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] Vec d :=
  (EuclideanSpace.proj i).smulRight (Pi.single j (1 : ℝ)) -
    (EuclideanSpace.proj j).smulRight (Pi.single i (1 : ℝ))

private theorem sgfA_apply (i j : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    sgfA i j u = u i • Pi.single j (1 : ℝ) - u j • Pi.single i (1 : ℝ) := rfl

/-- The pairing of the kernel with a test function: the integral over the whole space vanishes. -/
private theorem sgf_kernel_zero (hd : 0 < d) (i j : Fin d) {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (y : Vec d) :
    ∫ x, fderiv ℝ φ x (sgfA i j (newtonKernel (toLp 2 (x - y)))) = 0 := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun u => φ (ofLp u + y)
  have hg : ∀ u : EuclideanSpace ℝ (Fin d), HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) => ofLp u + y)
      e.toContinuousLinearMap u := fun u => (e.toContinuousLinearMap.hasFDerivAt).add_const y
  have hψd : ∀ u v, fderiv ℝ ψ u v = fderiv ℝ φ (ofLp u + y) (ofLp v) := fun u v => by
    have h := ((hφ.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp u (hg u)
    exact congrFun (congrArg DFunLike.coe h.fderiv) v
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (e.toContinuousLinearMap.contDiff.add contDiff_const)
  have hψc : HasCompactSupport ψ :=
    hc.comp_homeomorph ((e.toHomeomorph).trans (Homeomorph.addRight y))
  have key := sgcurl_kernel hd i j hψ hψc
  have he := PiLp.volume_preserving_toLp (Fin d)
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun u => fderiv ℝ φ (ofLp u + y) (sgfA i j (newtonKernel u))
  have h1 : (∫ x, fderiv ℝ φ x (sgfA i j (newtonKernel (toLp 2 (x - y))))) =
      ∫ x : Vec d, G (toLp 2 x) := by
    rw [← integral_sub_right_eq_self (fun x : Vec d => G (toLp 2 x)) y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [G, sub_add_cancel]
  rw [h1, he.integral_comp (MeasurableEquiv.toLp 2 (Vec d)).measurableEmbedding G]
  have h2 : ∀ u, G u = (newtonSphereArea d)⁻¹ * ((‖u‖ ^ d)⁻¹ * (u i * fderiv ℝ ψ u (EuclideanSpace.single j (1:ℝ)) -
      u j * fderiv ℝ ψ u (EuclideanSpace.single i (1:ℝ)))) := fun u => by
    simp only [G, hψd, newtonKernel, map_smul, sgfA_apply, map_sub, smul_eq_mul]
    simp
  simp_rw [h2]
  rw [integral_const_mul, key, mul_zero]

/-- **The Newtonian field is curl free**: `∫_Q (F_i ∂_jφ - F_j ∂_iφ) = 0` for `φ ∈ C¹_c(Q)`. -/
theorem sgfield_curl (hd : 0 < d) (ha : 0 < a) (hb : MemLp b ∞ (volume.restrict (openCube z a)))
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hQ : tsupport φ ⊆ openCube z a)
    (i j : Fin d) :
    ∫ x in openCube z a, (newtonField z a b x i * fderiv ℝ φ x (Pi.single j (1 : ℝ)) -
      newtonField z a b x j * fderiv ℝ φ x (Pi.single i (1 : ℝ))) = 0 := by
  let μ : Measure (Vec d) := volume.restrict (openCube z a)
  let ℓ : Vec d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun x => (fderiv ℝ φ x).comp (sgfA i j)
  have hℓ : Continuous ℓ := (hφ.continuous_fderiv one_ne_zero).clm_comp continuous_const
  obtain ⟨M, hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv one_ne_zero)
  have hf : Integrable (uncurry fun y x : Vec d => b y * ℓ x (newtonKernel (toLp 2 (x - y)))) (μ.prod μ) :=
    sgf_prod_integrable hd ha hb hℓ (C := M * ‖sgfA i j‖) fun x =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  have hkernel (y : Vec d) : (∫ x, ℓ x (newtonKernel (toLp 2 (x - y))) ∂μ) = 0 := by
    rw [← sgf_kernel_zero hd i j hφ hc y, ← integral_indicator (newton_cube_measurable z a)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ openCube z a
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      change 0 = fderiv ℝ φ x _
      rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hQ ht)), zero_apply]
  calc
    _ = ∫ x, ∫ y, b y * ℓ x (newtonKernel (toLp 2 (x - y))) ∂μ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (newton_cube_measurable z a)] with x hx
      have h1 : ℓ x (newtonField z a b x) = newtonField z a b x i * fderiv ℝ φ x (Pi.single j (1 : ℝ)) -
          newtonField z a b x j * fderiv ℝ φ x (Pi.single i (1 : ℝ)) := by
        simp only [ℓ, ContinuousLinearMap.comp_apply, sgfA_apply, map_sub, map_smul, smul_eq_mul]
      rw [← h1]
      have h2 : newtonField z a b x = ∫ y, b y • newtonKernel (toLp 2 (x - y)) ∂μ := rfl
      rw [h2, ← (ℓ x).integral_comp_comm (newton_field_integrableOn hd ha hb (subset_closure hx))]
      simp only [map_smul, smul_eq_mul]
      rfl
    _ = ∫ y, ∫ x, b y * ℓ x (newtonKernel (toLp 2 (x - y))) ∂μ ∂μ := (integral_integral_swap hf).symm
    _ = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [integral_const_mul, hkernel, mul_zero, Pi.zero_apply]

end IntermittentField
