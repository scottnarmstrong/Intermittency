module

public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.Defs.energyTensor
import IntermittentField.Frozen.eq_cubeMatrix_iff
import IntermittentField.Frozen.localComparison_mean_gradient
import IntermittentField.Frozen.localComparison_energy_solution
import IntermittentField.Frozen.vecDot_energyTensor
import IntermittentField.Local.Base.Comparison
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.LocalStability.Reg.HarmonicComparison
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.A2.ParentReadout

/-! Local energy comparisons used in the equipartition proof. -/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling.Root Algsuperdiff.Section4.Provider.ExcessDecay
open Homogenization.Book.Ch02
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem equi_sqrt_energy {U : Set (Vec d)} {ν : ℝ} (hν : 0 ≤ ν) (G : Vec d → Vec d) :
    Real.sqrt (volumeAverage U fun x ↦ ν * vecNormSq (G x)) =
      Real.sqrt ν * Real.sqrt (volumeAverage U fun x ↦ vecNormSq (G x)) := by
  rw [← Real.sqrt_mul hν]
  congr 1
  unfold volumeAverage
  rw [integral_const_mul, mul_left_comm]

/-- On each subcube the normalized energy controls the square of the mean slope. -/
theorem equi_cubeMatrix_sq_le (hd : 2 ≤ d) (M : ABKModel d) (m l : ℤ)
    (x : Vec d) (hQ : cube x l ⊆ cube 0 m) (ω : ℤ → ShellField d) (e : Vec d) :
    haveI := neZero_of_model M
    let E := cubeError M m x l (1 / 32) ω
    vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube x l) ω) e) ^ 2 ≤
      (1 + Real.sqrt 2 * E + 2 * E ^ 2) *
        (sigmaBar M m / sigmaBar M l *
          vecDot e (matVecMul (energyTensor M m (cube x l) ω) e)) := by
  let := neZero_of_model M
  intro E
  let U := cube (0 : Vec d) m
  let Q := cube x l
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1
  let S := rootCutoffShift M.nu 1 x l m ω
  let b : CoeffField d := fun p ↦ a p - S
  let σ := sigmaBar M l
  have hσ : 0 < σ := (Annealed.sigmaBar M l).2
  have hσm : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  obtain ⟨F, _, hFg, hF, _⟩ := TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain 0 m).1
    (cube_isDomain 0 m) a ha e
  let w := F.restrict (cube_isDomain x l).1 hQ
  have hskew := rootCutoffShift_isSkew M.nu 1 x l m ω
  have hb : IsUniformlyElliptic Q b := by
    simpa only [compare_rotCube_one] using Root.rootAdjusted_elliptic M.nu_pos
      (R := 1) (one_mem _) x l m ω
  have hsym : ∀ᵐ p ∂volume.restrict Q, symmPart (b p) = M.nu • (1 : Mat d) := by
    filter_upwards with p
    change symmPart (a p - S) = _
    rw [symmPart_sub_const_of_skew hskew]
    ext i j
    simp only [symmPart, Matrix.smul_apply, smul_eq_mul, a]
    linarith only [coeffField_add_swap M.nu m ω p i j]
  have hw : IsDivFormWeakSolutionOn b Q w 0 :=
    (localBase_solution_sub_skew hskew w).mpr (isDivFormWeakSolutionOn_restrict
      (cube_isDomain x l).1 hQ hF)
  have heq := (eq_cubeMatrix_iff M.nu_pos m 0 Q (cube_isDomain x l) hQ ω _).1 rfl e
  let G := solutionGrad U (cube_isDomain 0 m) a ha e 0
  have hgw : w.grad =ᵐ[volume.restrict Q] G :=
    ae_restrict_of_ae_restrict_of_subset hQ hFg
  have hv : volumeAverageVec Q w.grad = cubeAverage M.nu_pos m 0 ω Q e := by
    ext i
    change volumeAverage Q (fun p ↦ w.grad p i) = volumeAverage Q (fun p ↦ G p i)
    unfold volumeAverage
    rw [integral_congr_ae (hgw.mono fun _ h ↦ congrFun h i)]
  have hs := localComparison_mean_gradient d hd x l b hb M.nu M.nu_pos hsym σ hσ
    w hw (1 / 32) (by norm_num)
  change vecNorm (volumeAverageVec Q w.grad) ^ 2 ≤ (1 + Real.sqrt 2 * E + 2 * E ^ 2) * _ at hs
  rw [heq, ← hv, vecDot_energyTensor M m x l hQ ω e]
  let D := volumeAverage Q fun p ↦ M.nu * vecNormSq (w.grad p)
  have hD : 0 ≤ D := compare_average_nonneg (fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
  have hDG : D = volumeAverage Q (fun p ↦ M.nu * vecNormSq (G p)) := by
    unfold D volumeAverage
    rw [integral_congr_ae (hgw.mono fun _ h ↦ congrArg (fun z ↦ M.nu * vecNormSq z) h)]
  rw [← equi_sqrt_energy M.nu_pos.le w.grad, ← div_eq_inv_mul, ← Real.sqrt_div hD,
    Real.sq_sqrt (div_nonneg hD hσ.le)] at hs
  change _ ≤ (1 + Real.sqrt 2 * E + 2 * E ^ 2) *
    (sigmaBar M m / σ * ((sigmaBar M m)⁻¹ * volumeAverage Q (fun p ↦ M.nu * vecNormSq (G p))))
  rw [← hDG, show sigmaBar M m / σ * ((sigmaBar M m)⁻¹ * D) = D / σ by
    field_simp [hσm.ne']]
  exact hs

/-- The upper energy bound on the full cube, including the unit affine datum. -/
theorem equi_energyTensor_top_le (hd : 2 ≤ d) (M : ABKModel d) (m : ℤ)
    (ω : ℤ → ShellField d) (e : Vec d) (he : vecNorm e = 1) :
    vecDot e (matVecMul (energyTensor M m (cube 0 m) ω) e) ≤
      (1 + 2 * cubeError M m 0 m (1 / 32) ω) ^ 2 := by
  let := neZero_of_model M
  let U := cube (0 : Vec d) m
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1
  let G := solutionGrad U (cube_isDomain 0 m) a ha e 0
  let σ := sigmaBar M m
  have hσ : 0 < σ := (Annealed.sigmaBar M m).2
  have hsym : ∀ᵐ p ∂volume.restrict U, symmPart (a p) = M.nu • (1 : Mat d) := by
    filter_upwards with p
    ext i j
    simp only [symmPart, Matrix.smul_apply, smul_eq_mul, a]
    linarith only [coeffField_add_swap M.nu m ω p i j]
  have hs := localComparison_energy_solution d hd 0 m a ha M.nu M.nu_pos hsym σ hσ
    e (1 / 32) (by norm_num)
  let D := volumeAverage U fun p ↦ M.nu * vecNormSq (G p)
  have hD : 0 ≤ D := compare_average_nonneg (fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
  change (Real.sqrt σ)⁻¹ * (Real.sqrt M.nu * Real.sqrt (volumeAverage U fun p ↦ vecNormSq (G p)))
      ≤ (1 + 2 * homogErrorS (1 / 32) 1 0 m a σ) * vecNorm e at hs
  rw [he, mul_one, ← equi_sqrt_energy M.nu_pos.le G, ← div_eq_inv_mul,
    ← Real.sqrt_div hD] at hs
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (D / σ)) hs 2
  rw [Real.sq_sqrt (div_nonneg hD hσ.le)] at hsq
  have hshift : rootCutoffShift M.nu 1 (0 : Vec d) m m ω = 0 := by
    ext i j
    simp only [rootCutoffShift, le_refl, ite_true, sub_self, volumeAverageMat, volumeAverage,
      Matrix.zero_apply, integral_zero, mul_zero]
  rw [vecDot_energyTensor M m 0 m (fun _ h ↦ h) ω e, cubeError, hshift]
  simpa only [sub_zero, D, G, σ, a, div_eq_inv_mul] using hsq

end IntermittentField
