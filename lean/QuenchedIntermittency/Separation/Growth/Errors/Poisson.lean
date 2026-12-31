module

public import QuenchedIntermittency.Separation.Growth.Errors.Readout
public import QuenchedIntermittency.Separation.CameronMartin.Shells
public import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import AnomalousScaling.Fresh.Inner.Dilation
import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.LocalStability.Meas.Solution
public import AnomalousScaling.Prelim.Compare.FaceGeometry
import SpontaneousStochasticity.Affine.ScaleNorm
import SpontaneousStochasticity.Radial.WeakTranslation

/-! # The Poisson solution for one active shell -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel
open scoped Pointwise

namespace QuenchedIntermittency.Separation

/-- Transport the unit-shift Poisson solution in Lemma 10.2 to the physical
cube at shell \(k\). The weak equation has coefficient \(\sigma I\) and
the shell forcing \(F_k \xi\). The three readouts scale by the relative
amplitude \(K 3^{\gamma k}/\sigma\). -/
theorem qigrowA_scaled_poisson {d : ℕ} (L J k : ℤ) (hJL : -J ≤ L)
    (γ K σ : ℝ) (hK : 0 < K) (hσ : 0 < σ)
    (f : ShellField d) (ξ : Vec d) (I : Finset ℤ) (hk : k ∈ I)
    (w : H10Function (cube (0 : Vec d) L))
    (hw : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) L)
      w.toH1Function (fun x ↦ matVecMul (f x) ξ)) :
    let U := cube (0 : Vec d) L
    let W := cube (0 : Vec d) (L + k)
    let V₀ := cube (0 : Vec d) (-J)
    let V := cube (0 : Vec d) (-J + k)
    let η := K * (3 : ℝ) ^ (γ * (k : ℝ)) / σ
    ∃ ψ : H10Function W,
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) W ψ.toH1Function
        (fun x ↦ matVecMul (qicm_shellShift γ f K I k x) ξ) ∧
      cubeOscillation W (L + k) ψ.toH1Function.toFun = η * cubeOscillation U L w.toH1Function.toFun ∧
      let w₀ := w.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J)).1
        (compare_cube_mono 0 hJL)
      let ψ₀ := ψ.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J + k)).1
        (compare_cube_mono 0 (add_le_add_left hJL k))
      affineSlope V (cube_isDomain (0 : Vec d) (-J + k)) (ψ₀.memL2.toLp ψ₀.toFun) =
        η • affineSlope V₀ (cube_isDomain (0 : Vec d) (-J)) (w₀.memL2.toLp w₀.toFun) ∧
      affineExcessScaled (-J + k) V ψ₀.toFun = η * affineExcessScaled (-J) V₀ w₀.toFun := by
  intro U W V₀ V η
  let r := (3 : ℝ) ^ k
  have hr : 0 < r := zpow_pos three_pos _
  have hη : 0 < η := div_pos (mul_pos hK (Real.rpow_pos_of_pos three_pos _)) hσ
  have hW : W = r • U := Fresh.zero_cube_dilation L k
  have hU : U = r⁻¹ • W := by rw [hW, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  let wCast := w.castDomain hU
  let ψ : H10Function W := (η * r) • wCast.unscale (inv_pos.mpr hr)
  have hval (x : Vec d) : ψ.toH1Function.toFun x = (η * r) * w.toH1Function.toFun (r⁻¹ • x) := by
    change (η * r) * (wCast.unscale (inv_pos.mpr hr)).toH1Function.toFun x = _
    rw [H10Function.unscale_toH1Function, H1Function.unscale_toFun,
      H10Function.castDomain_toH1Function_toFun]
  have hgrad (x : Vec d) : ψ.toH1Function.grad x = η • w.toH1Function.grad (r⁻¹ • x) := by
    change (η * r) • (wCast.unscale (inv_pos.mpr hr)).toH1Function.grad x = _
    rw [H10Function.unscale_toH1Function, H1Function.unscale_grad,
      H10Function.castDomain_toH1Function_grad, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
  let F (x : Vec d) := matVecMul (f x) ξ
  let G (x : Vec d) := matVecMul (qicm_shellShift γ f K I k x) ξ
  have hF : MemVectorL2 U F :=
    Fresh.memVectorL2_oneShellForcing (cube_isDomain (0 : Vec d) L).2.1 f ξ
  have hG : MemVectorL2 W G :=
    Fresh.memVectorL2_oneShellForcing (cube_isDomain (0 : Vec d) (L + k)).2.1 _ ξ
  have hload (x : Vec d) : G x = (σ * η) • F (r⁻¹ • x) := by
    have hc : K * (3 : ℝ) ^ (γ * (k : ℝ)) = σ * η := by dsimp only [η]; field_simp
    dsimp only [G, F]
    rw [qicm_shellShift_apply, ite_eq_left hk, smul_smul, hc, smul_matVecMul]
  have hsol : IsSolenoidalOn U (fun x ↦ w.toH1Function.grad x + F x) := by
    intro φ
    have hh := hw φ
    simp only [show ∀ x : Vec d, matVecMul (1 : Mat d) x = x from Matrix.one_mulVec] at hh
    simp only [vecDot_add_left]
    rw [integral_add (LocalStability.locMeas_integrable_vecDot w.toH1Function.grad_memVectorL2
      φ.toH1Function.grad_memVectorL2) (LocalStability.locMeas_integrable_vecDot hF
      φ.toH1Function.grad_memVectorL2)]
    exact add_eq_zero_iff_eq_neg.mpr hh
  have hS := Book.Ch02.IsSolenoidalOn.dilateSet hr hW hsol
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro φ
    have hplus :
        (∫ x in W, vecDot (σ • ψ.toH1Function.grad x + G x) (φ.toH1Function.grad x)) = 0 := by
      calc
        _ = ∫ x in W, (σ * η) *
            vecDot (w.toH1Function.grad (r⁻¹ • x) + F (r⁻¹ • x)) (φ.toH1Function.grad x) := by
          apply integral_congr_ae (.of_forall fun x ↦ ?_)
          rw [hgrad, hload, smul_smul, ← smul_add, vecDot_smul_left]
        _ = 0 := by rw [integral_const_mul, hS φ, mul_zero]
    simp only [vecDot_add_left, vecDot_smul_left] at hplus
    rw [integral_add ((LocalStability.locMeas_integrable_vecDot
      ψ.toH1Function.grad_memVectorL2 φ.toH1Function.grad_memVectorL2).const_mul σ)
      (LocalStability.locMeas_integrable_vecDot hG φ.toH1Function.grad_memVectorL2),
      integral_const_mul] at hplus
    rw [laplacian_pairing]
    exact eq_neg_of_add_eq_zero_left hplus
  · exact (qigrowA_scaled_readout L k hη w.toH1Function.memL2 ψ.toH1Function.memL2
      (.of_forall fun x ↦ by
        change ψ.toH1Function.toFun (r • x) = _
        rw [hval, inv_smul_smul₀ hr.ne'])).2.2
  · intro w₀ ψ₀
    have hread := qigrowA_scaled_readout (-J) k hη w₀.memL2 ψ₀.memL2
      (.of_forall fun x ↦ by
        change ψ.toH1Function.toFun (r • x) = _
        rw [hval, inv_smul_smul₀ hr.ne']
        rfl)
    exact ⟨hread.1, hread.2.1⟩

end QuenchedIntermittency.Separation
