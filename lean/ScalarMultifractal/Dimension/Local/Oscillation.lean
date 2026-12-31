module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Root.ExpA.Far
import IntermittentField.Exponents.Projections.Coefficients

/-! # The oscillation and the projections of a solution on a good cube (Section 5.4)

Source: `sections/05-dimension.tex:131-134` and `157-161`: *The intermittent field*, (11.10) and
(11.12), on a cube `P = x + □_r` with `e(P; m) ≤ 1`, so that `Z = 1 + e(P; m) ≤ 2`, with the skew
matrix `H = (k_m - k_r)_P` and `σ_0 = σ̄_r`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Dimension.Local

variable {d : ℕ}

/-- The average energy density is nonnegative. -/
theorem volumeAverage_energy_nonneg {ν : ℝ} (hν : 0 ≤ ν) (U : Set (Vec d)) (G : Vec d → Vec d) :
    0 ≤ volumeAverage U fun y ↦ ν * vecNormSq (G y) :=
  mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ mul_nonneg hν (vecNormSq_nonneg _))

/-- ***The intermittent field*, (11.10) and (11.12), on a good cube.** If `u` solves `-∇·a_m∇u = 0`
on `x + □_r` and `e(x + □_r; m) ≤ 1`, then `σ̄_r M(x + □_r; u)²` and
`σ̄_r 3^{-r/2} [∇u]²_{B^{-1/4}_{2,2}}` are at most `C ⨍ ν|∇u|²`, with `C` depending on `d` only. -/
theorem exists_oscillation_besov_le_energy (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) (r m : ℤ),
      cubeError M m x r (1 / 32) ω ≤ 1 →
      ∀ u : H1Function (cube x r),
        IsDivFormWeakSolutionOn (coeffField M.nu m ω).toFun (cube x r) u 0 →
        sigmaBar M r * cubeOscillation (cube x r) r u.toFun ^ 2 ≤
            C * volumeAverage (cube x r) (fun y ↦ M.nu * vecNormSq (u.grad y)) ∧
          ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 2 : ℝ) * r)) * (ENNReal.ofReal (sigmaBar M r) *
              besovNegSeminorm (1 / 4) 1 x r u.grad ^ 2) ≤
            ENNReal.ofReal (C * volumeAverage (cube x r) fun y ↦ M.nu * vecNormSq (u.grad y)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exproj_osc (d := d)
  obtain ⟨C₂, hC₂, H₂⟩ := exproj_besov (d := d)
  refine ⟨4 * C₁ + 4 * C₂, by positivity, fun M ω x r m he u hu ↦ ?_⟩
  have h₁ := H₁ x r
  have h₂ := H₂ x r
  rw [compare_rotCube_one] at h₁ h₂
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x r).2.1
  have hs : ∀ᵐ p ∂volume.restrict (cube x r),
      symmPart (coeffField M.nu m ω p) = M.nu • (1 : Mat d) := .of_forall fun p ↦
    FirstOrder.osa_symmPart_coeffField M.nu m ω p
  have hH := Root.rootCutoffShift_isSkew M.nu 1 x r m ω
  have hZ : 1 + homogErrorS (1 / 32) 1 x r
      (fun z ↦ coeffField M.nu m ω z - Root.rootCutoffShift M.nu 1 x r m ω) (sigmaBar M r) ≤ 2 := by
    have he' : homogErrorS (1 / 32) 1 x r
      (fun z ↦ coeffField M.nu m ω z - Root.rootCutoffShift M.nu 1 x r m ω) (sigmaBar M r) ≤ 1 := he
    linarith only [he']
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hD := volumeAverage_energy_nonneg M.nu_pos.le (cube x r) u.grad
  have b₁ := h₁ _ ha M.nu M.nu_pos hs _ hH _ 2 hσ hZ u hu
  have b₂ := h₂ _ ha M.nu M.nu_pos hs _ hH _ 2 hσ hZ u hu
  rw [← volumeAverage_smul] at b₁ b₂
  constructor
  · exact b₁.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₂]) hD)
  · refine (mul_le_mul' le_rfl le_self_add).trans (b₂.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (by linarith only [hC₁]) hD

end ScalarMultifractal.Dimension.Local
