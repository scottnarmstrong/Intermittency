module

public import AnomalousScaling.TwoLevel.B12.ShellResponse
public import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.Frozen.eq_solution_iff

/-!
# Continuous gradients of the upper-shell responses

The response at diffusivity `σ` has the gradient of the unit-diffusivity
response divided by `σ`. This identifies the spatial representative used
in the moment estimates with the gradients in the slope decomposition.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

private theorem solutionZeroTrace_const_eq_inv_smul {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {σ : ℝ} (hσ : 0 < σ)
    (f : VectorL2 U) :
    solutionZeroTrace U hU (fun _ ↦ σ • (1 : Mat d))
        (const_isUniformlyElliptic hσ U) 0 f =
      σ⁻¹ • solutionZeroTrace U hU (fun _ ↦ 1) (Fresh.isUniformlyElliptic_one U) 0 f := by
  let w := solutionZeroTrace U hU (fun _ ↦ 1) (Fresh.isUniformlyElliptic_one U) 0 f
  let G := (hilbertVectorL2ToVectorL2 (U := U)).comp ZeroTraceSobolev.gradient
  symm
  apply (eq_solution_iff U hU _ _ _ _ _).2
  intro v
  have hw := (eq_solution_iff U hU (fun _ ↦ 1) (Fresh.isUniformlyElliptic_one U) 0 f w).1 rfl v
  have hg : G (σ⁻¹ • w) =ᵐ[volume.restrict U] fun x ↦ σ⁻¹ • G w x := by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  refine (integral_congr_ae (hg.mono fun x hx ↦ ?_)).trans hw
  change vecDot (matVecMul (σ • (1 : Mat d)) (0 + G (σ⁻¹ • w) x)) (G v x) =
    vecDot (matVecMul (1 : Mat d) (0 + G w x)) (G v x)
  simp only [zero_add, hx, smul_matVecMul, show ∀ u : Vec d, matVecMul (1 : Mat d) u = u
    from Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]

/-- The `L²` gradient of the constant-coefficient response agrees with the scaled shell matrix. -/
theorem twoLevel_shellResponse_gradient_ae {z : Vec d} {m : ℤ} {σ : ℝ} (hσ : 0 < σ)
    (j : ShellField d) (ξ : Vec d) :
    let U := cube z m
    let hU := cube_isDomain z m
    let f := (memLp_twoLevel_shell_mulVec j (memLp_two_const_cube z m ξ)).toLp _
    let ψ := solutionZeroTrace U hU (fun _ ↦ σ • (1 : Mat d))
      (const_isUniformlyElliptic hσ U) 0 f
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) =ᵐ[volume.restrict U]
      fun x ↦ σ⁻¹ • matVecMul (Fresh.oneShellMatrix hU j x) ξ := by
  intro U hU f ψ
  let w := solutionZeroTrace U hU (fun _ ↦ 1) (Fresh.isUniformlyElliptic_one U) 0 f
  have hψ : ψ = σ⁻¹ • w := solutionZeroTrace_const_eq_inv_smul hU hσ f
  have h := Fresh.solutionGrad_oneShell_ae hU (Fresh.isUniformlyElliptic_one U) j ξ f
    (MemLp.coeFn_toLp (memLp_twoLevel_shell_mulVec j (memLp_two_const_cube z m ξ)))
  have he := Fresh.oneShellMatrix_mulVec_ae hU j ξ
  rw [hψ, map_smul, map_smul]
  filter_upwards [Lp.coeFn_smul σ⁻¹ (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)),
    h, he] with x hx h1 h2
  change _ = _ at hx
  rw [hx, Pi.smul_apply, h2, ← h1]
  change _ = σ⁻¹ • (0 + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x)
  rw [zero_add]

end AnomalousScaling.TwoLevel
