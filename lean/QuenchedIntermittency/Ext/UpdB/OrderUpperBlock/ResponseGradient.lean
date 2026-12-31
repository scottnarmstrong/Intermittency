module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockColumns
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.AffineFit
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.ResponseContinuity
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Splitting
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.Fresh.Cov.Gradient
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.LocalStability.Reg.CampanatoReadout
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.B3.Equations
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import AnomalousScaling.TwoLevel.Defs.Pythagoras

/-! # The gradients of the responses of a block

Step 5f(b) of Section 11 (`sections/12-order.tex:233`). The gradient of the response to finitely
many shells is the sum of the one-shell matrices of the cube, and the Poincaré inequality bounds the
slope and the excess of the response, relative to a linear function, by the mean square of the
gradient.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Provider.Schauder
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- The gradient of the response to the shells of `I` is `σ⁻¹ ∑_{k ∈ I} Ψ_{k,W} e_i`. -/
theorem shellResponse_grad_ae [NeZero d] (σ : ℝ) (x : Vec d) (l : ℤ) (I : Finset ℤ)
    (ω : ℤ → ShellField d) (i : Fin d) :
    (shellResponse σ x l I ω i).toH1Function.grad =ᵐ[volume.restrict (cube x l)] fun y ↦
      matVecMul (σ⁻¹ • ∑ k ∈ I, oneShellMatrix (cube_isDomain x l) (ω k) y) (basisVec i) := by
  have hU := compare_cube_domain x l
  choose u hu hgrad using fun k ↦
    exists_oneShell_h10_weak (cube_isDomain x l) hU.1 (ω k) (basisVec i)
  obtain ⟨Z, -, hZ⟩ := exists_zeroTrace_combination I (fun _ ↦ σ⁻¹) u
  have hg := memVectorL2_shells σ x l I ω i
  have hforce (k : ℤ) : MemVectorL2 (cube x l) fun y ↦ matVecMul (ω k y) (basisVec i) :=
    memVectorL2_oneShellForcing (cube_isDomain x l).2.1 (ω k) (basisVec i)
  have hsolZ : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x l) Z.toH1Function
      (fun y ↦ σ⁻¹ • matVecMul (∑ k ∈ I, ω k y) (basisVec i)) := by
    intro η
    have hint {P : Vec d → Vec d} (hP : MemVectorL2 (cube x l) P) :
        Integrable (fun y ↦ vecDot (P y) (η.toH1Function.grad y)) (volume.restrict (cube x l)) :=
      LocalStability.locMeas_integrable_vecDot hP η.toH1Function.grad_memVectorL2
    have hone (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v
    have hk (k : ℤ) : ∫ y in cube x l, vecDot ((u k).toH1Function.grad y) (η.toH1Function.grad y) =
        -∫ y in cube x l, vecDot (matVecMul (ω k y) (basisVec i)) (η.toH1Function.grad y) := by
      have h := hu k η
      simp only [hone, vecDot_neg_left, integral_neg] at h
      exact h
    have hsum (y : Vec d) : matVecMul (∑ k ∈ I, ω k y) (basisVec i) =
        ∑ k ∈ I, matVecMul (ω k y) (basisVec i) := Matrix.sum_mulVec _ _ _
    have hdot (f : ℤ → Vec d) (w : Vec d) : vecDot (∑ k ∈ I, f k) w = ∑ k ∈ I, vecDot (f k) w := by
      simp only [vecDot, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    simp only [hone, hZ, hsum, hdot, vecDot_smul_left, integral_const_mul]
    rw [integral_finsetSum _ fun k _ ↦ (hint (u k).toH1Function.grad_memVectorL2).const_mul _,
      integral_finsetSum _ fun k _ ↦ hint (hforce k), Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, hk, mul_neg]
  let w : H10Function (cube x l) := shellResponse σ x l I ω i + (-1 : ℝ) • Z
  have hsol := isWeakSolution_sub hg hg (isWeakSolution_shellResponse σ x l I ω i) hsolZ
  have h0 := dirichlet_grad_bound (σ := 1) one_pos
    (g := fun y ↦ σ⁻¹ • matVecMul (∑ k ∈ I, ω k y) (basisVec i) +
      (-1 : ℝ) • σ⁻¹ • matVecMul (∑ k ∈ I, ω k y) (basisVec i))
    (hg.add (hg.const_smul (-1 : ℝ))) w (by simpa only [one_smul] using hsol)
  have hz : (fun y ↦ vecNorm (σ⁻¹ • matVecMul (∑ k ∈ I, ω k y) (basisVec i) +
      (-1 : ℝ) • σ⁻¹ • matVecMul (∑ k ∈ I, ω k y) (basisVec i))) = fun _ ↦ (0 : ℝ) := by
    funext y
    rw [neg_one_smul, add_neg_cancel]
    simp [vecNorm]
  rw [hz, normalizedL2On_const (hU.1.isOpen.measure_pos _ hU.2.1) hU.2.2.1, abs_zero, mul_zero] at h0
  have hm : MemLp (fun y ↦ vecNorm (w.toH1Function.grad y)) 2 (volume.restrict (cube x l)) :=
    (memHilbertVectorL2_hilbertifyVecField w.toH1Function.grad_memVectorL2).norm
  have hw : ∀ᵐ y ∂volume.restrict (cube x l), w.toH1Function.grad y = 0 := by
    have h₁ := toReal_eLpNorm_eq_sqrt_volume_mul_normalizedL2On
      (isBox_cube x l).volume_toReal_pos hm
    rw [le_antisymm h0 (normalizedL2On_nonneg _ _), mul_zero, ENNReal.toReal_eq_zero_iff] at h₁
    have h₂ := (eLpNorm_eq_zero_iff two_ne_zero).1
      (h₁.resolve_right hm.eLpNorm_lt_top.ne)
    filter_upwards [h₂] with y hy
    funext a
    exact abs_nonpos_iff.1 ((compare_abs_le_vecNorm _ a).trans_eq hy)
  filter_upwards [hw, (ae_ball_iff I.countable_toSet).2 fun k _ ↦ hgrad k] with y h₁ h₂
  have h₃ : (shellResponse σ x l I ω i).toH1Function.grad y + (-1 : ℝ) • Z.toH1Function.grad y = 0 :=
    h₁
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h₃
  rw [h₃, hZ, ← Finset.smul_sum, ← Finset.sum_congr rfl h₂]
  change _ = Matrix.mulVec _ _
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  rfl

/-- The mean square of the gradient matrix of the response, relative to a fixed matrix, is finite. -/
theorem memLp_gradientMatrix_sub [NeZero d] (σ : ℝ) (x : Vec d) (l : ℤ) (I : Finset ℤ)
    (ω : ℤ → ShellField d) (T : Mat d) : MemLp (fun y ↦ matrixOperatorNorm
      (σ⁻¹ • ∑ k ∈ I, oneShellMatrix (cube_isDomain x l) (ω k) y - T)) 2
        (volume.restrict (cube x l)) := by
  let A (y : Vec d) := σ⁻¹ • ∑ k ∈ I, oneShellMatrix (cube_isDomain x l) (ω k) y
  have hW := (cube_isDomain x l).1.measurableSet
  have hvol : volume (cube x l) ≠ ⊤ := (compare_cube_domain x l).2.2.1
  have : IsFiniteMeasure (volume.restrict (cube x l)) := isFiniteMeasure_restrict.2 hvol
  have hc : ContinuousOn (fun y ↦ A y - T) (cube x l) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun b ↦ ?_
    simp only [A, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact (continuousOn_finsetSum _ fun k _ ↦
      continuousOn_oneShellMatrix_apply (cube_isDomain x l) (ω k) a b).const_mul _
  have hentry (a b : Fin d) : MemLp (fun y ↦ |(A y - T) a b|) 2 (volume.restrict (cube x l)) := by
    have h := ((shellResponse σ x l I ω b).toH1Function.grad_memL2 a).sub
      (memLp_const (T a b) : MemLp (fun _ : Vec d ↦ T a b) 2 (volume.restrict (cube x l)))
    refine (h.ae_eq ?_).abs
    filter_upwards [shellResponse_grad_ae σ x l I ω b] with y hy
    rw [Pi.sub_apply, hy]
    simp [A, matVecMul, basisVec, Pi.single_apply]
  refine (memLp_finsetSum Finset.univ fun p : Fin d × Fin d ↦ fun _ ↦ hentry p.1 p.2).mono
    ((ShellField.continuous_matrixOperatorNorm.comp_continuousOn hc).aestronglyMeasurable hW)
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  exact Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry (A y - T)

/-- The slope of the response against `T e_i`, and its excess, on a smaller concentric cube are at
most the mean square of the difference of the gradient matrix and `T`. -/
theorem exists_shellResponse_fit_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ) (x : Vec d) (l v : ℤ) (I : Finset ℤ) (ω : ℤ → ShellField d)
      (i : Fin d) (T : Mat d), v ≤ l →
      vecNorm (cubeSlope x v (shellResponse σ x l I ω i).toH1Function.toFun -
          matVecMul T (basisVec i)) +
        cubeExcess x v (shellResponse σ x l I ω i).toH1Function.toFun ≤
      C * normalizedL2On (cube x v) (fun y ↦ matrixOperatorNorm
        (σ⁻¹ • ∑ k ∈ I, oneShellMatrix (cube_isDomain x l) (ω k) y - T)) := by
  obtain ⟨C, hC, hosc⟩ := OrderTiltEvent.exists_cubeOscillation_le_grad d
  refine ⟨15 * C, by positivity, fun σ x l v I ω i T hvl ↦ ?_⟩
  have hsub : cube x v ⊆ cube x l := compare_cube_mono x hvl
  let t := matVecMul T (basisVec i)
  let ψ := (shellResponse σ x l I ω i).toH1Function
  let u : H1Function (cube x v) := ψ.restrict (cube_isDomain x v).1 hsub
  let w : H1Function (cube x v) := u + (-1 : ℝ) • twoRemAffine x v t
  have hψ : MemLp ψ.toFun 2 (volume.restrict (cube x v)) := memLp_child hvl ψ.memL2
  have haff := memLp_affine x v 0 t
  have hneg : MemLp (fun y ↦ (-1 : ℝ) * affineEval 0 t y) 2 (volume.restrict (cube x v)) :=
    haff.const_mul _
  have ew : w.toFun = fun y ↦ ψ.toFun y + (-1 : ℝ) * affineEval 0 t y := by
    funext y
    change ψ.toFun y + (-1 : ℝ) * (twoRemAffine x v t).toFun y = _
    rw [twoRemAffine_toFun, affineEval, zero_add]
  have hslope : cubeSlope x v w.toFun = cubeSlope x v ψ.toFun - t := by
    rw [ew, cubeSlope_add hψ hneg, cubeSlope_smul _ haff, cubeSlope_affine, neg_one_smul,
      sub_eq_add_neg]
  have hexc : cubeExcess x v ψ.toFun ≤ cubeExcess x v w.toFun := by
    have h := cubeExcess_add_le w.memL2 haff
    rw [cubeExcess_affine, add_zero] at h
    refine le_of_eq_of_le (congrArg _ (funext fun y ↦ ?_)) h
    rw [ew]
    ring
  have hfit := (cubeFit_le_oscillation w.memL2).trans
    (mul_le_mul_of_nonneg_left (hosc x v w) (by norm_num))
  rw [cubeFit, hslope, one_mul] at hfit
  refine ((add_le_add_right hexc _).trans hfit).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg))) hC) (by norm_num)
  refine integral_mono_of_nonneg (.of_forall fun y ↦ sq_nonneg _)
    ((memLp_gradientMatrix_sub σ x l I ω T).mono_measure
      (Measure.restrict_mono hsub le_rfl)).integrable_sq ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (shellResponse_grad_ae σ x l I ω i)]
    with y hy
  have eg : w.grad y = matVecMul
      (σ⁻¹ • ∑ k ∈ I, oneShellMatrix (cube_isDomain x l) (ω k) y - T) (basisVec i) := by
    change ψ.grad y + (-1 : ℝ) • (twoRemAffine x v t).grad y = _
    rw [twoRemAffine_grad, hy, neg_one_smul, ← sub_eq_add_neg]
    exact (Matrix.sub_mulVec _ _ _).symm
  refine pow_le_pow_left₀ (vecNorm_nonneg _) ?_ 2
  rw [eg]
  exact (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
    (mul_le_of_le_one_right (matrixOperatorNorm_nonneg _) (vecNorm_basisVec_le_one i))

end QuenchedIntermittency.OrderBlock
