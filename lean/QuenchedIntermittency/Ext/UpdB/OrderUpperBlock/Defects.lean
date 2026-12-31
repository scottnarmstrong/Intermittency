module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Readout
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-! # The defects of the inner responses

The quantities `|ΔT_j| + Eᵃ_j`, `τ_j` and `m_j` of Step 5d of Section 11
(`sections/12-order.tex:180–182`), summed over the coordinate directions, and their
use in an arbitrary direction, part (iv) (`sections/12-order.tex:210`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- The error `|ΔT| + Eᵃ` of the active response `ψ` against the matrix `T`, summed over the
coordinate directions and read on `x + □_v`. -/
@[expose] noncomputable def activeDefect (x : Vec d) (v : ℤ) (T : Mat d)
    (ψ : Fin d → Vec d → ℝ) : ℝ :=
  ∑ i, (vecNorm (cubeSlope x v (ψ i) - matVecMul T (basisVec i)) + cubeExcess x v (ψ i))

/-- The size `τ` of the buffer response, read on `x + □_v`. -/
@[expose] noncomputable def bufferDefect (x : Vec d) (v : ℤ) (ψ : Fin d → Vec d → ℝ) : ℝ :=
  ∑ i, cubeFit 1 x v (ψ i)

/-- The oscillation `m` of the response to the shells inside the block. -/
@[expose] noncomputable def innerOscillation (x : Vec d) (l : ℤ) (ψ ψ' : Fin d → Vec d → ℝ) : ℝ :=
  ∑ i, cubeOscillation (cube x l) l (fun y ↦ ψ i y + ψ' i y)

theorem activeDefect_nonneg (x : Vec d) (v : ℤ) (T : Mat d) (ψ : Fin d → Vec d → ℝ) :
    0 ≤ activeDefect x v T ψ :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (vecNorm_nonneg _) (cubeExcess_nonneg _ _ _)

theorem bufferDefect_nonneg (x : Vec d) (v : ℤ) (ψ : Fin d → Vec d → ℝ) :
    0 ≤ bufferDefect x v ψ :=
  Finset.sum_nonneg fun _ _ ↦ cubeFit_nonneg zero_le_one _ _ _

theorem innerOscillation_nonneg (x : Vec d) (l : ℤ) (ψ ψ' : Fin d → Vec d → ℝ) :
    0 ≤ innerOscillation x l ψ ψ' :=
  Finset.sum_nonneg fun _ _ ↦ oscillation_nonneg _ _ _

private theorem memLp_combination {x : Vec d} {v : ℤ} {ψ : Fin d → Vec d → ℝ}
    (hψ : ∀ i, MemLp (ψ i) 2 (volume.restrict (cube x v))) (ξ : Vec d) (T : Finset (Fin d)) :
    MemLp (fun y ↦ ∑ i ∈ T, ξ i * ψ i y) 2 (volume.restrict (cube x v)) :=
  memLp_finsetSum _ fun i _ ↦ (hψ i).const_mul (ξ i)

/-- The active response in the direction `ξ` against `T ξ`. -/
theorem activeDefect_combination {x : Vec d} {v : ℤ} {ψ : Fin d → Vec d → ℝ}
    (hψ : ∀ i, MemLp (ψ i) 2 (volume.restrict (cube x v))) (T : Mat d) (ξ : Vec d) :
    vecNorm (cubeSlope x v (fun y ↦ ∑ i, ξ i * ψ i y) - matVecMul T ξ) +
      cubeExcess x v (fun y ↦ ∑ i, ξ i * ψ i y) ≤ activeDefect x v T ψ * vecNorm ξ := by
  classical
  have hξ : matVecMul T ξ = ∑ i, ξ i • matVecMul T (basisVec i) := by
    funext k
    have hcol (i : Fin d) : matVecMul T (basisVec i) k = T k i := by
      simp [matVecMul, basisVec, Pi.single_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcol]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have key (S : Finset (Fin d)) :
      vecNorm (cubeSlope x v (fun y ↦ ∑ i ∈ S, ξ i * ψ i y) -
          ∑ i ∈ S, ξ i • matVecMul T (basisVec i)) +
        cubeExcess x v (fun y ↦ ∑ i ∈ S, ξ i * ψ i y) ≤
      ∑ i ∈ S, (vecNorm (cubeSlope x v (ψ i) - matVecMul T (basisVec i)) +
        cubeExcess x v (ψ i)) * vecNorm ξ := by
    induction S using Finset.induction_on with
    | empty =>
      have h0 : (fun _ : Vec d ↦ (0 : ℝ)) = affineEval 0 (0 : Vec d) := by
        funext y; simp [affineEval, vecDot]
      simp only [Finset.sum_empty]
      rw [h0, cubeSlope_affine, cubeExcess_affine, sub_zero]
      simp [vecNorm]
    | insert i S hi ih =>
      have hf := (hψ i).const_mul (ξ i)
      have hg := memLp_combination hψ ξ S
      simp only [Finset.sum_insert hi]
      rw [cubeSlope_add hf hg, cubeSlope_smul (ξ i) (hψ i)]
      have h₁ := cubeExcess_add_le hf hg
      have h₂ := cubeExcess_smul_le (ξ i) (hψ i)
      have h₃ := chain_vecNorm_add_le (ξ i • (cubeSlope x v (ψ i) - matVecMul T (basisVec i)))
        (cubeSlope x v (fun y ↦ ∑ i ∈ S, ξ i * ψ i y) - ∑ i ∈ S, ξ i • matVecMul T (basisVec i))
      rw [chain_vecNorm_smul] at h₃
      have h₄ := mul_le_mul_of_nonneg_right (compare_abs_le_vecNorm ξ i)
        (add_nonneg (vecNorm_nonneg (cubeSlope x v (ψ i) - matVecMul T (basisVec i)))
          (cubeExcess_nonneg x v (ψ i)))
      have h₅ : ξ i • cubeSlope x v (ψ i) + cubeSlope x v (fun y ↦ ∑ i ∈ S, ξ i * ψ i y) -
          (ξ i • matVecMul T (basisVec i) + ∑ i ∈ S, ξ i • matVecMul T (basisVec i)) =
          ξ i • (cubeSlope x v (ψ i) - matVecMul T (basisVec i)) +
            (cubeSlope x v (fun y ↦ ∑ i ∈ S, ξ i * ψ i y) -
              ∑ i ∈ S, ξ i • matVecMul T (basisVec i)) := by
        module
      rw [h₅]
      linarith only [ih, h₁, h₂, h₃, h₄]
  rw [hξ, activeDefect, Finset.sum_mul]
  exact key Finset.univ

/-- The buffer response in the direction `ξ`. -/
theorem bufferDefect_combination {x : Vec d} {v : ℤ} {ψ : Fin d → Vec d → ℝ}
    (hψ : ∀ i, MemLp (ψ i) 2 (volume.restrict (cube x v))) (ξ : Vec d) :
    cubeFit 1 x v (fun y ↦ ∑ i, ξ i * ψ i y) ≤ bufferDefect x v ψ * vecNorm ξ := by
  have h0 (e : Vec d) : matVecMul (0 : Mat d) e = 0 := Matrix.zero_mulVec e
  have h := activeDefect_combination hψ 0 ξ
  simpa only [activeDefect, h0, sub_zero, bufferDefect, cubeFit, one_mul] using h

/-- The oscillation of the inner response in the direction `ξ`. -/
theorem innerOscillation_combination {x : Vec d} {l : ℤ} {ψ ψ' : Fin d → Vec d → ℝ}
    (hψ : ∀ i, MemLp (fun y ↦ ψ i y + ψ' i y) 2 (volume.restrict (cube x l))) (ξ : Vec d) :
    cubeOscillation (cube x l) l (fun y ↦ ∑ i, ξ i * (ψ i y + ψ' i y)) ≤
      innerOscillation x l ψ ψ' * vecNorm ξ := by
  classical
  have key (S : Finset (Fin d)) :
      cubeOscillation (cube x l) l (fun y ↦ ∑ i ∈ S, ξ i * (ψ i y + ψ' i y)) ≤
        ∑ i ∈ S, cubeOscillation (cube x l) l (fun y ↦ ψ i y + ψ' i y) * vecNorm ξ := by
    induction S using Finset.induction_on with
    | empty => simp [cubeOscillation, normalizedL2On, volumeAverage]
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      refine (oscillation_add_le ((hψ i).const_mul (ξ i)) (memLp_combination hψ ξ S)).trans
        (add_le_add ?_ ih)
      have hs : cubeOscillation (cube x l) l (fun y ↦ ξ i * (ψ i y + ψ' i y)) =
          |ξ i| * cubeOscillation (cube x l) l (fun y ↦ ψ i y + ψ' i y) := by
        have h : volumeAverage (cube x l) (fun y ↦ ξ i * (ψ i y + ψ' i y)) =
            ξ i * volumeAverage (cube x l) (fun y ↦ ψ i y + ψ' i y) := by
          simp only [volumeAverage, integral_const_mul]
          ring
        rw [cubeOscillation, h]
        simp only [← mul_sub]
        rw [normalizedL2On_const_mul, cubeOscillation]
        ring
      rw [hs, mul_comm]
      exact mul_le_mul_of_nonneg_left (compare_abs_le_vecNorm ξ i) (oscillation_nonneg _ _ _)
  rw [innerOscillation, Finset.sum_mul]
  exact key Finset.univ

end QuenchedIntermittency.OrderBlock
