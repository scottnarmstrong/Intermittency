module

public import IntermittentField.Frozen.Defs.cubeError
public import LagrangianIntermittency.Frozen.Defs.dissipation
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.A2.ParentReadout

/-! Proof of the theorem `LagrangianIntermittency.dissipation_cube_le`
(`sections/01-statements.tex:469`), the proof of `03-cubes.tex:17`: test the equation of `u_m[ξ]`
with `u_m[ξ] - ℓ_ξ ∈ H¹₀`, then (2.16) and `𝔍 ≤ ℰ²` (`AnomalousScaling.energy_affine_core`); the
cutoff shift of `cubeError` vanishes on `□_m` itself. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

theorem dissipation_cube_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (m : ℤ) (ξ : Vec d)
    (hξ : Book.Ch02.vecNorm ξ = 1) (ω : ℤ → ShellField d) :
    dissipation M m (cube 0 m) ξ ω ≤
      sigmaBar M m * (1 + Real.sqrt 2 * cubeError M m 0 m (1 / 8) ω) ^ 2 := by
  have _hyps := And.intro (And.intro hd hcstar) (And.intro hM hRot)
  have hNe := neZero_of_model M
  let U := cube (0 : Vec d) m
  let a := coeffField M.nu m ω
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  obtain ⟨F, -, hFg, hF, w, hw⟩ := TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain 0 m).1
    (cube_isDomain 0 m) a ha ξ
  have hsym : ∀ᵐ p ∂volume.restrict U, symmPart (a p) = M.nu • (1 : Mat d) := by
    filter_upwards with p
    ext i j
    simp only [symmPart, Matrix.smul_apply, smul_eq_mul, a]
    linarith only [coeffField_add_swap M.nu m ω p i j]
  have hshift : Root.rootCutoffShift M.nu 1 (0 : Vec d) m m ω = 0 := by
    ext i j
    simp only [Root.rootCutoffShift, le_refl, ite_true, sub_self, volumeAverageMat, volumeAverage,
      Matrix.zero_apply, integral_zero, mul_zero]
  have hE : cubeError M m 0 m (1 / 8) ω = homogErrorS (1 / 8) 1 0 m a (sigmaBar M m) := by
    simp only [cubeError, hshift, sub_zero, a]
  have hell : IsUniformlyElliptic (rotCube 1 0 m) a := by
    rwa [compare_rotCube_one]
  have hJ := coarseJ_le_homogErrorS_sq (one_mem _) hell (by norm_num : (0 : ℝ) < 1 / 8) hσ
  rw [compare_rotCube_one] at hJ
  have hvol : (volume U).toReal ≠ 0 := by
    exact (ENNReal.toReal_pos (volume_cube_pos 0 m).ne' (volume_cube_lt_top 0 m).ne).ne'
  have hE0 := homogErrorS_nonneg (σ := sigmaBar M m) (a := a.toFun) (by norm_num : (0 : ℝ) < 1 / 8)
    (1 : Mat d) (0 : Vec d) m
  have h := (Real.sqrt_le_left (by positivity)).1 (energy_affine_core (compare_cube_domain 0 m).1
    hvol ha hσ ξ F hF w hw hE0 hJ)
  rw [hE]
  have hD : dissipation M m U ξ ω =
      volumeAverage U fun y ↦ vecDot (F.grad y) (matVecMul (a y) (F.grad y)) := by
    rw [compare_average_energy hsym]
    unfold dissipation volumeAverage
    rw [integral_const_mul]
    have h2 : ∫ x in U, vecNormSq (F.grad x) = ∫ x in U, vecNormSq (solutionGrad (cube 0 m)
        (cube_isDomain 0 m) (coeffField M.nu m ω) ha ξ 0 x) :=
      integral_congr_ae (hFg.mono fun _ hx ↦ congrArg vecNormSq hx)
    rw [h2]
    ring
  rw [hD]
  refine h.trans (le_of_eq ?_)
  rw [hξ]
  simp only [mul_one, mul_pow, Real.sq_sqrt hσ.le]
  ring

end LagrangianIntermittency.Provider
