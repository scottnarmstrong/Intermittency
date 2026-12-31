module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import ScalarMultifractal.Levels.LOne.Projections
public import ScalarMultifractal.Levels.Parent.Viscous
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Weighted.TransferB.Fields
import IntermittentField.Exponents.Joining.Window.Pair
import IntermittentField.Exponents.Projections.Coefficients
import ScalarMultifractal.Levels.LOne.Caccioppoli

/-!
# The energy of a solution in the subcubes of `D`

Source: `sections/07-levels.tex:105-109, 120` (proof of Proposition 7.5, Steps 3 and 5). On a cube `Q` in `D` whose
coefficient variable is at most `Z`, the energy density bounds the oscillation of the solution and its mean gradient,
and is bounded on the cube with the same centre and a ninth of the side by the oscillation and by the `L¹`
oscillation.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open ScalarMultifractal.Levels.Parent ScalarMultifractal.Levels.LOne

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ} [NeZero d]

/-- The mean of the energy density `ν |∇u^ν[ξ]|²` over the cube `q + □_i`. -/
@[expose] noncomputable def meanEnergy (M : ABKModel d) (ω : ℤ → ShellField d) (ξ q : Vec d) (i : ℤ) : ℝ :=
  (∫ x in cube q i, energyDensity M ω ξ x) / ((3 : ℝ) ^ i) ^ d

theorem meanEnergy_nonneg (M : ABKModel d) (ω : ℤ → ShellField d) (ξ q : Vec d) (i : ℤ) : 0 ≤ meanEnergy M ω ξ q i :=
  div_nonneg (integral_nonneg fun x ↦ energyDensity_nonneg M ω ξ x) (by positivity)

/-- The solution in `D` as a function of `H¹`. -/
theorem exists_solution (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∃ u : H1Function (cube (0 : Vec d) 0), IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube 0 0) u 0 ∧
      u.toFun =ᵐ[volume.restrict (cube 0 0)] solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 ∧
      u.grad =ᵐ[volume.restrict (cube 0 0)] solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 := by
  obtain ⟨u, -, h1, -, -, h2, h3, -⟩ := exjwin_pair (coeffField M.nu 0 ω) (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ
  exact ⟨u, h1, h2, h3⟩

/-- The mean energy in terms of the gradient of a representative. -/
theorem meanEnergy_eq {M : ABKModel d} {ω : ℤ → ShellField d} {ξ : Vec d} {G : Vec d → Vec d}
    (hG : G =ᵐ[volume.restrict (cube 0 0)] solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) {q : Vec d} {i : ℤ} (hq : cube q i ⊆ cube 0 0) :
    meanEnergy M ω ξ q i = M.nu * volumeAverage (cube q i) fun p ↦ vecNormSq (G p) := by
  have h : ∫ x in cube q i, energyDensity M ω ξ x = ∫ x in cube q i, M.nu * vecNormSq (G x) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hq hG] with x hx
    rw [energyDensity, hx]
  rw [meanEnergy, h, integral_const_mul, volumeAverage, chain_volume_cube]
  ring

/-- **The energy estimates in a cube.** -/
theorem exists_energy_bounds (d : ℕ) [NeZero d] (hd : 2 ≤ d) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d)
    (u : H1Function (cube (0 : Vec d) 0)), IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube 0 0) u 0 →
    u.grad =ᵐ[volume.restrict (cube 0 0)] solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 →
    ∀ (q : Vec d) (i : ℤ), cube q i ⊆ cube 0 0 → ∀ Z : ℝ,
    1 + homogErrorS (1 / 32) 1 q i (fun y ↦ coeffField M.nu 0 ω y - volumeAverageMat (cube q i) (shellBand ω i 0)) (sigmaBar M i) ≤ Z →
    sigmaBar M i * cubeOscillation (cube q i) i u.toFun ^ 2 ≤ C * Z ^ 2 * meanEnergy M ω ξ q i ∧
    meanEnergy M ω ξ q (i - 2) ≤ C * Z ^ 4 * sigmaBar M i * cubeOscillation (cube q i) i u.toFun ^ 2 ∧
    meanEnergy M ω ξ q (i - 2) ≤ C * Z ^ (4 * d + 4) * sigmaBar M i * oscillationOne (cube q i) i u.toFun ^ 2 ∧
    sigmaBar M i * vecNormSq (volumeAverageVec (cube q i) u.grad) ≤ C * Z ^ 2 * meanEnergy M ω ξ q i := by
  obtain ⟨C₁, hC₁, H₁⟩ := exproj_osc (d := d)
  obtain ⟨C₂, hC₂, H₂⟩ := exproj_cacc (d := d)
  obtain ⟨C₃, hC₃, H₃⟩ := caccioppoli_oscillationOne d hd
  refine ⟨C₁ + C₂ + C₃ + 2, by linarith, fun M ω ξ u hu hG q i hq Z hZ ↦ ?_⟩
  rw [show rotCube (1 : Mat d) = cube from funext₂ compare_rotCube_one] at H₁ H₂
  have H₄ := @exproj_mean d _ q i
  rw [show rotCube (1 : Mat d) = cube from funext₂ compare_rotCube_one] at H₄
  have ha := coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain q i).2.1
  have hs : ∀ᵐ p ∂volume.restrict (cube q i), symmPart (coeffField M.nu 0 ω p) = M.nu • (1 : Mat d) :=
    .of_forall fun p ↦ FirstOrder.osa_symmPart_coeffField M.nu 0 ω p
  have hH : matTranspose (volumeAverageMat (cube q i) (shellBand ω i 0)) = -volumeAverageMat (cube q i) (shellBand ω i 0) := 
    Weighted.matTranspose_volumeAverageMat_of_skew (measurableSet_cube q i) fun y _ ↦ matTranspose_shellBand ω i 0 y
  have hσ : 0 < sigmaBar M i := (Annealed.sigmaBar M i).2
  have hv := isDivFormWeakSolutionOn_restrict (cube_isDomain q i).1 hq hu
  have hq2 : cube q (i - 2) ⊆ cube 0 0 := (chainA_cube_subset q (by omega)).trans hq
  have hE := meanEnergy_eq hG hq
  have hE2 := meanEnergy_eq hG hq2
  have h1 := H₁ q i _ ha M.nu M.nu_pos hs _ hH _ Z hσ hZ _ hv
  have h2 := H₂ q i _ ha M.nu M.nu_pos hs _ hH _ Z hσ hZ _ hv q (by rw [sub_self, norm_zero]; positivity)
  have h3 := H₃ q i _ ha M.nu M.nu_pos hs _ hH _ Z hσ hZ _ hv
  have h4 := H₄ ha M.nu_pos hs hH hσ hZ _ hv
  change sigmaBar M i * cubeOscillation (cube q i) i u.toFun ^ 2 ≤ C₁ * Z ^ 2 *
    (M.nu * volumeAverage (cube q i) fun p ↦ vecNormSq (u.grad p)) at h1
  change M.nu * volumeAverage (cube q (i - 2)) (fun p ↦ vecNormSq (u.grad p)) ≤
    C₂ * Z ^ 4 * sigmaBar M i * cubeOscillation (cube q i) i u.toFun ^ 2 at h2
  change M.nu * volumeAverage (cube q (i - 2)) (fun p ↦ vecNormSq (u.grad p)) ≤
    C₃ * Z ^ (4 * d + 4) * sigmaBar M i * oscillationOne (cube q i) i u.toFun ^ 2 at h3
  change sigmaBar M i * vecNormSq (volumeAverageVec (cube q i) u.grad) ≤ 2 * Z ^ 2 *
    (M.nu * volumeAverage (cube q i) fun p ↦ vecNormSq (u.grad p)) at h4
  rw [← hE] at h1 h4
  rw [← hE2] at h2 h3
  have hZ4 : (0 : ℝ) ≤ Z ^ (4 * d + 4) := by rw [show 4 * d + 4 = 2 * (2 * d + 2) by ring, pow_mul']; positivity
  have he := meanEnergy_nonneg M ω ξ q i
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, h4.trans ?_⟩ <;> gcongr <;> linarith

end ScalarMultifractal.Levels.OneParent
