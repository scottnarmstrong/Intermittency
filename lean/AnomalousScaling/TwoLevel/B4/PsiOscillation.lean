module

public import AnomalousScaling.TwoLevel.B4.Psi
public import AnomalousScaling.TwoLevel.Defs.Partition
import AnomalousScaling.TwoLevel.B4.GradientOscillation
import AnomalousScaling.TwoLevel.B12.ShellResponse
import AnomalousScaling.TwoLevel.B12.ResponseGradient
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# Oscillations of the upper-band response

Apply the local Poincaré estimate to the gradient representative of the
fresh potential. The same supremum controls oscillations computed in
the parent and in its child.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- Step 4's bound on the oscillations of the fresh potential on any
subdomain cube. The accepted almost sure event can be chosen independently
of the direction because the shell expansion holds on the lower-tail event. -/
theorem exists_twoRem_psi_averagedOscillation_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ABKModel d) (n L m : ℤ), L ≤ m →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      let b := latticePt n (0 : Fin d → ℤ)
      let Ψ := upperBandGradientSup M b L m ω
      Ψ ≠ ⊤ →
      ∀ (ξ : Vec d) (ψ : H1Function (cube b m)),
        ψ.toFun =ᵐ[volume.restrict (cube b m)] (twoPsi M n L m ω ξ).toL2 →
        ∀ (z : Vec d) (r : ℤ), cube z r ⊆ cube b m →
        ∀ {V : Set (Vec d)}, MeasurableSet V → V ⊆ cube z r → ∀ l : ℤ,
          ENNReal.ofReal (averagedOscillation z r l ψ.toFun V) ≤
            ENNReal.ofReal C * Ψ * ENNReal.ofReal (vecNorm ξ) := by
  obtain ⟨C, hC, HC⟩ := exists_twoRem_averagedOscillation_le_of_grad d
  refine ⟨C, hC, ?_⟩
  intro M n L m hLm ω hω b Ψ hΨ ξ ψ hψ z r hz V hV hsub l
  let U := cube b m
  let σ := sigmaBar M L
  let a : CoeffField d := fun _ ↦ σ • (1 : Mat d)
  let W := twoPsi M n L m ω ξ
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  let ha := const_isUniformlyElliptic hσ U
  let w (k : ℤ) := solutionZeroTrace U (cube_isDomain b m) a ha 0
    ((memLp_twoLevel_shell_mulVec (ω k) (memLp_two_const_cube b m ξ)).toLp _)
  let G (k : ℤ) := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w k))
  have hW : W = ∑ k ∈ Finset.Ioc L m, w k :=
    solutionZeroTrace_bandData_eq_shell_sum b m ha ω hω hLm (memLp_two_const_cube b m ξ)
  have hG : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient W) =ᵐ[volume.restrict U]
      fun x ↦ matVecMul (upperBandGradient M b L m ω x) ξ := by
    rw [hW, map_sum, map_sum]
    have hae : ∀ᵐ x ∂volume.restrict U, ∀ k : ℤ, G k x =
        σ⁻¹ • matVecMul (Fresh.oneShellMatrix (cube_isDomain b m) (ω k) x) ξ :=
      ae_all_iff.2 fun k ↦ twoLevel_shellResponse_gradient_ae hσ (ω k) ξ
    refine (Lp.coeFn_fun_finsetSum (Finset.Ioc L m) G).trans ?_
    filter_upwards [hae] with x hx
    simp only [hx, upperBandGradient, smul_matVecMul, ← Finset.smul_sum]
    congr 1
    exact (Matrix.sum_mulVec (Finset.Ioc L m) (fun k ↦ Fresh.oneShellMatrix (cube_isDomain b m) (ω k) x) ξ).symm
  obtain ⟨ψ₀, hψ₀, hgrad⟩ := ZeroTraceSobolev.exists_h10Function (compare_cube_domain b m).1 W
  have hψ₀' : ψ₀.toH1Function.toFun =ᵐ[volume.restrict U] W.toL2 := by
    rw [← hψ₀]
    exact ψ₀.toH1Function.coeFn_toScalarL2.symm
  have hgrad' : ψ₀.toH1Function.grad =ᵐ[volume.restrict U]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient W) := by
    rw [← hgrad]
    exact ψ₀.toH1Function.coeFn_gradToVectorL2.symm
  have hψg := Homogenization.Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq
    (cube_isDomain b m).1 (hψ.trans hψ₀'.symm)
  have hbound : ∀ᵐ p ∂volume.restrict U, ∀ k, |ψ.grad p k| ≤ Ψ.toReal * vecNorm ξ := by
    filter_upwards [(hψg.trans hgrad').trans hG, ae_restrict_mem (cube_isDomain b m).1.measurableSet]
      with p hp hpU k
    have H : matrixOperatorNorm (upperBandGradient M b L m ω p) ≤ Ψ.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hΨ).1
        (le_iSup (fun x : cube b m ↦ ENNReal.ofReal (matrixOperatorNorm (upperBandGradient M b L m ω x)))
          ⟨p, hpU⟩)
    rw [hp]
    refine ((norm_le_pi_norm _ k).trans (ShellField.norm_vec_le_vecNorm _)).trans ?_
    exact (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm ..).trans
      (mul_le_mul_of_nonneg_right H (vecNorm_nonneg _))
  let ψr := ψ.restrict (cube_isDomain z r).1 hz
  have hb : ∀ᵐ p ∂volume.restrict (cube z r), ∀ k, |ψr.grad p k| ≤ Ψ.toReal * vecNorm ξ :=
    ae_restrict_of_ae_restrict_of_subset hz hbound
  have H := ENNReal.ofReal_le_ofReal (HC z r ψr (mul_nonneg ENNReal.toReal_nonneg (vecNorm_nonneg _))
    hb hV hsub l)
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hΨ,
    ← mul_assoc] at H
  exact H

end AnomalousScaling.TwoLevel
