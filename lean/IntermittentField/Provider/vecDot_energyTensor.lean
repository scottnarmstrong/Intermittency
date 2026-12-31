module

public import IntermittentField.Frozen.Defs.energyTensor
import IntermittentField.Frozen.gradMatrix_ae_eq_iff
import AnomalousScaling.TwoLevel.Defs.LinearSlope

/-! Proof of the theorem `IntermittentField.vecDot_energyTensor` (`sections/01-statements.tex:46`):
`e·𝕐_Q e = σ̄_m⁻¹ ⨍_Q ν|∇u_m[e]|²`.

The quadratic form of `JᵗJ` is `|Je|²`; `J e = ∇u_m[e]` a.e. on `□_m` by `gradMatrix_ae_eq_iff`;
the entries of `J` are `L²(Q)`, so those of `JᵗJ` are integrable and `e·(⨍_Q JᵗJ)e = ⨍_Q |Je|²`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem vecDot_energyTensor (M : ABKModel d) (m : ℤ) (q : Vec d) (k : ℤ)
    (hQ : cube q k ⊆ cube 0 m) (ω : ℤ → ShellField d) (e : Vec d) :
    haveI := neZero_of_model M
    vecDot e (matVecMul (energyTensor M m (cube q k) ω) e) =
      (sigmaBar M m)⁻¹ * volumeAverage (cube q k) fun x ↦
        M.nu * vecNormSq (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e 0 x) := by
  have hNe := neZero_of_model M
  set J := gradMatrix M.nu_pos m ω with hJ
  set G : Vec d → Vec d → Vec d := fun ξ ↦ solutionGrad (cube 0 m) (cube_isDomain 0 m)
    (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 with hG
  have hae : ∀ ξ, ∀ᵐ x ∂volume.restrict (cube q k), matVecMul (J x) ξ = G ξ x := fun ξ ↦
    ae_restrict_of_ae_restrict_of_subset hQ
      ((gradMatrix_ae_eq_iff M.nu_pos m ω J).1 Filter.EventuallyEq.rfl ξ)
  have hcol : ∀ i j, MemLp (fun x ↦ J x i j) 2 (volume.restrict (cube q k)) := fun i j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
      ((AnomalousScaling.TwoLevel.memLp_slope_add_grad 0 m (Pi.single j 1) _).mono_measure
        (Measure.restrict_mono hQ le_rfl))
  have hF : ∀ i j, Integrable (fun x ↦ ((J x).transpose * J x) i j)
      (volume.restrict (cube q k)) := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact integrable_finsetSum _ fun l _ ↦ (hcol l i).integrable_mul (hcol l j)
  have hquad : ∀ x, vecDot e (matVecMul ((J x).transpose * J x) e) =
      vecNormSq (matVecMul (J x) e) := fun x ↦ by
    change e ⬝ᵥ ((J x).transpose * J x).mulVec e = (J x).mulVec e ⬝ᵥ (J x).mulVec e
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have havg : vecDot e (matVecMul (volumeAverageMat (cube q k)
      fun x ↦ (J x).transpose * J x) e) =
      volumeAverage (cube q k) fun x ↦ vecNormSq (matVecMul (J x) e) := by
    have hint : ∫ x in cube q k, vecDot e (matVecMul ((J x).transpose * J x) e) =
        ∑ i, e i * ∑ j, (∫ x in cube q k, ((J x).transpose * J x) i j) * e j := by
      simp only [vecDot, matVecMul]
      rw [integral_finsetSum _ fun i _ ↦ (integrable_finsetSum _ fun j _ ↦
        (hF i j).mul_const _).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hF i j).mul_const _]
      simp only [integral_mul_const]
    have hr : volumeAverage (cube q k) (fun x ↦ vecNormSq (matVecMul (J x) e)) =
        (volume (cube q k)).toReal⁻¹ * ∑ i, e i * ∑ j,
          (∫ x in cube q k, ((J x).transpose * J x) i j) * e j := by
      rw [← hint, volumeAverage]
      simp only [hquad]
    rw [hr]
    simp only [volumeAverageMat, volumeAverage, vecDot, matVecMul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcongr : volumeAverage (cube q k) (fun x ↦ M.nu * vecNormSq (G e x)) =
      M.nu * volumeAverage (cube q k) (fun x ↦ vecNormSq (matVecMul (J x) e)) := by
    unfold volumeAverage
    rw [integral_const_mul, mul_left_comm]
    congr 2
    refine integral_congr_ae ((hae e).mono fun x hx ↦ ?_)
    simp only [hx]
  have hsm : vecDot e (matVecMul (energyTensor M m (cube q k) ω) e) =
      M.nu / sigmaBar M m * vecDot e (matVecMul (volumeAverageMat (cube q k)
        fun x ↦ (J x).transpose * J x) e) := by
    unfold energyTensor
    change e ⬝ᵥ Matrix.mulVec ((M.nu / sigmaBar M m) • volumeAverageMat (cube q k)
      fun x ↦ (J x).transpose * J x) e = _
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rfl
  rw [hsm, havg, hcongr]
  ring
