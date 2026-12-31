module

public import IntermittentField.Inviscid.Negative.Path.Solution
import IntermittentField.Inviscid.Bridge.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.Defs.Skew
import AnomalousScaling.Prelim.Measurability.Cutoff
import SpontaneousStochasticity.Twoform.Flux

/-!
# The viscous local energy identity `(e.inv.viscous)` (Lemma 7.3)

`sections/07-inviscid.tex:196-199`. Testing the equation of `u = u^ν_0[ξ]` with `χ u`
(`χ ∈ C^∞_c(D)`), with `𝐤_0 ∇u · ∇u = 0` and `u ∇u` in the gradient of `χ`,
`∫ χ ν |∇u|² = -ν ∫ ∇u · (u ∇χ) - ∫ (𝐤_0 ∇u) · (u ∇χ)`.
The paper writes the first term on the right as `(ν/2) ∫ u² Δχ`; the form here is the one the pairing
`⟨𝟙_D J^ν_0 ξ, 𝐤_0^t ∇χ u⟩` of the next step consumes.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "U" => cube (0 : Vec d) 0

/-- The level-zero stream is skew: `(𝐤_0)ᵀ = -𝐤_0`. -/
theorem ivbal_stream_skew (ω : ℤ → ShellField d) (x : Vec d) :
    matTranspose (coeffField 0 0 ω x) = -coeffField 0 0 ω x := by
  ext i j
  have := coeffField_add_swap (d := d) 0 0 ω x j i
  simp only [matTranspose, Matrix.transpose_apply, Matrix.neg_apply]
  simp at this
  linarith

private theorem ivbal_skew_diag (ω : ℤ → ShellField d) (x : Vec d) (p : Vec d) :
    vecDot (matVecMul (coeffField 0 0 ω x) p) p = 0 := by
  have he : vecDot (matVecMul (coeffField 0 0 ω x) p) p =
      -vecDot (matVecMul (coeffField 0 0 ω x) p) p := by
    conv_lhs => rw [← vecDot_matVecMul_transpose, ivbal_stream_skew, neg_matVecMul,
      vecDot_neg_right, vecDot_comm]
  linarith only [he]

/-- **`(e.inv.viscous)`** (07:196-199). -/
theorem ivbal_viscous (ν : ℝ) (ω : ℤ → ShellField d) (u : H1Function (cube (0 : Vec d) 0))
    (hu : IsDivFormWeakSolutionOn (coeffField ν 0 ω) (cube 0 0) u 0) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ cube 0 0) :
    ∫ x in cube (0 : Vec d) 0, χ x * ν * vecNormSq (u.grad x) =
      -ν * (∫ x in cube (0 : Vec d) 0,
          vecDot (u.grad x) (fun i ↦ u x * fderiv ℝ χ x (basisVec i))) -
        ∫ x in cube (0 : Vec d) 0,
          vecDot (matVecMul (coeffField 0 0 ω x) (u.grad x)) (fun i ↦ u x * fderiv ℝ χ x (basisVec i)) := by
  have hU : IsOpenBoundedConvexDomain (cube (0 : Vec d) 0) := isOpenBoundedConvexDomain_cube_zero 0
  let z := u.mulContDiffHasCompactSupportToH10 hU hχ hc hs
  have hz := hu z
  have hg := WeakPoissonEquationOn.mulContDiffHasCompactSupportToH10_grad_ae u hU hχ hc hs
  let ψ : Vec d → Vec d := fun x i ↦ u x * fderiv ℝ χ x (basisVec i)
  let A : Vec d → ℝ := fun x ↦ χ x * ν * vecNormSq (u.grad x)
  let B : Vec d → ℝ := fun x ↦ ν * vecDot (u.grad x) (ψ x)
  let C : Vec d → ℝ := fun x ↦ vecDot (matVecMul (coeffField 0 0 ω x) (u.grad x)) (ψ x)
  have hae : (fun x ↦ vecDot (matVecMul (coeffField ν 0 ω x) (u.grad x)) (z.toH1Function.grad x)) =ᵐ[volume.restrict U]
      fun x ↦ A x + B x + C x := by
    filter_upwards [hg] with x hx
    rw [hx, ivbridge_coeffField_split, SpontaneousStochasticity.Twoform.twoform_matVecMul_viscous]
    have hgx : (fun j ↦ χ x * u.grad x j + u x * fderiv ℝ χ x (basisVec j)) = χ x • u.grad x + ψ x := by
      funext j; simp [ψ]
    rw [hgx, vecDot_add_left, vecDot_add_right, vecDot_add_right, vecDot_smul_left, vecDot_smul_right,
      vecDot_smul_left, vecDot_smul_right, ivbal_skew_diag]
    simp only [A, B, C, vecNormSq]
    ring
  have hψ : MemVectorL2 U ψ := by
    apply MemLp.of_eval
    intro i
    have hCD : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ fderiv ℝ χ x (basisVec i) :=
      (hχ.fderiv_right (by simp)).clm_apply contDiff_const
    have hDi : MemLp (fun x ↦ fderiv ℝ χ x (basisVec i)) ∞ (volume.restrict U) :=
      hCD.continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (basisVec i))
    exact u.memL2.fun_mul (r := 2) hDi
  have hχinf : MemLp χ ∞ (volume.restrict U) :=
    hχ.continuous.memLp_of_hasCompactSupport hc
  have hA : IntegrableOn A U volume := by
    have hT : IntegrableOn (fun x ↦ vecDot (u.grad x) (u.grad x)) U volume :=
      integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 u.grad_memVectorL2
    have HH : MemLp (fun x ↦ χ x * (ν * vecDot (u.grad x) (u.grad x))) 1 (volume.restrict U) :=
      hχinf.fun_mul (r := 1) ((memLp_one_iff_integrable.mpr hT).const_mul ν)
    refine (memLp_one_iff_integrable.mp HH).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change χ x * (ν * vecDot (u.grad x) (u.grad x)) = χ x * ν * vecDot (u.grad x) (u.grad x)
    ring
  have hB : IntegrableOn B U volume :=
    (integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 hψ).const_mul ν
  have hC : IntegrableOn C U volume := by
    let b : Fin d → Vec d → ℝ := fun j x ↦ ∑ i, coeffField 0 0 ω x i j * fderiv ℝ χ x (basisVec i)
    have hbc (j : Fin d) : Continuous (b j) := by
      refine continuous_finsetSum _ fun i _ ↦ ?_
      exact ((continuous_coeffField (d := d) 0 0 ω).matrix_elem i j).mul
        ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hbs (j : Fin d) : HasCompactSupport (b j) := by
      refine (hc.fderiv (𝕜 := ℝ)).mono' fun x hx ↦ subset_closure ?_
      by_contra h0
      apply hx
      simp [b, Function.notMem_support.mp h0]
    have hCj (j : Fin d) : Integrable (fun x ↦ u.grad x j * (u x * b j x)) (volume.restrict U) := by
      have hub : MemLp (fun x ↦ u x * b j x) 2 (volume.restrict U) :=
        MemLp.fun_mul (p := 2) (q := ∞) (r := 2) u.memL2
          ((hbc j).memLp_of_hasCompactSupport (hbs j))
      exact MemLp.integrable_mul (p := 2) (q := 2) (u.gradMemL2 j) hub
    have hCe : C = fun x ↦ ∑ j, u.grad x j * (u x * b j x) := by
      funext x
      simp only [C, ψ, b, vecDot, matVecMul, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hCe]
    exact integrable_finsetSum _ fun j _ ↦ hCj j
  have h0 : ∫ x in U, vecDot ((0 : Vec d → Vec d) x) (z.grad x) = 0 := by
    simp [vecDot]
  rw [h0, neg_zero, integral_congr_ae hae, integral_add (f := fun x ↦ A x + B x) (g := C) (hA.add hB) hC,
    integral_add (f := A) (g := B) hA hB] at hz
  have hBc : ∫ x in U, B x = ν * ∫ x in U, vecDot (u.grad x) (ψ x) :=
    integral_const_mul ν _
  change ∫ x in U, A x = -ν * (∫ x in U, vecDot (u.grad x) (ψ x)) - ∫ x in U, C x
  linarith only [hz, hBc]

end IntermittentField
