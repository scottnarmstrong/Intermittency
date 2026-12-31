module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.A2.ParentReadout
import ScalarMultifractal.Dimension.Local.Setting.Affine

/-! # The local Dirichlet problem with affine data (Lemma 5.3, Step 2)

Source: `sections/05-dimension.tex:144-147`, the bounds (e.dm.cmp.rem): AZ Lemma 5.7(a) for the
affine datum `ℓ_ζ` on a cube `W = x + □_r` with `e(W; r) ≤ 1`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.Dimension.Local

variable {d : ℕ}

/-- **(e.dm.cmp.rem).** There is `C`, depending on `d` only, such that on `W = x + □_r` with
`e(W; r) ≤ 1` the solution `F(W, ζ, 0; a_r)` has an `H¹(W)` representative `F` with
`M(W; w - F) ≤ E(w, W) + C e(W; r) |ζ|` for every `w ∈ L²(W)` with `∇ℓ(w, W) = ζ`. -/
theorem exists_affine_dirichlet (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) (r : ℤ),
      cubeError M r x r (1 / 32) ω ≤ 1 → ∀ ζ : Vec d,
      ∃ F : H1Function (cube x r),
        IsDivFormWeakSolutionOn (coeffField M.nu r ω).toFun (cube x r) F 0 ∧
        F.grad =ᵐ[volume.restrict (cube x r)] solutionGrad (cube x r) (cube_isDomain x r)
          (coeffField M.nu r ω)
          (coeffField_isUniformlyElliptic M.nu_pos r ω (cube_isDomain x r).2.1) ζ 0 ∧
        ∀ w : Vec d → ℝ, MemLp w 2 (volume.restrict (cube x r)) →
          ∀ c : ℝ, IsAffineMinimizer (cube x r) w c ζ →
          cubeOscillation (cube x r) r (fun y ↦ w y - F.toFun y) ≤
            affineExcessScaled r (cube x r) w + C * cubeError M r x r (1 / 32) ω * vecNorm ζ := by
  obtain ⟨C, hC, H⟩ := FirstOrder.osa_oscillation_affine d hd
  refine ⟨3 * C, by positivity, fun M ω x r he ζ ↦ ?_⟩
  have ha := coeffField_isUniformlyElliptic M.nu_pos r ω (cube_isDomain x r).2.1
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hs : ∀ᵐ p ∂volume.restrict (cube x r),
      symmPart (coeffField M.nu r ω p) = M.nu • (1 : Mat d) := .of_forall fun p ↦
    FirstOrder.osa_symmPart_coeffField M.nu r ω p
  obtain ⟨F, -, hFg, hF, hbc⟩ := TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain x r).1
    (cube_isDomain x r) (coeffField M.nu r ω) ha ζ
  refine ⟨F, hF, hFg, fun w hw c hmin ↦ ?_⟩
  have h₁ := (H x r _ ha M.nu M.nu_pos hs _ hσ ζ F hF hbc).2
  have h₂ := FirstOrder.fo_affine ha M.nu_pos.le hs hσ (s := 1 / 2) (by norm_num) ζ F hF hbc
  have hε : FirstOrder.foError (1 / 16) (sigmaBar M r) x r (coeffField M.nu r ω) ≤
      cubeError M r x r (1 / 32) ω :=
    (FirstOrder.foError_le (by norm_num) _ x r _
      (Root.rootCutoffShift_isSkew M.nu 1 x r r ω)).trans
      (homogErrorS_antitone (by norm_num) (by norm_num) 1 x r _ _)
  have hε₀ := FirstOrder.foError_nonneg (t := 1 / 16) (by norm_num) (sigmaBar M r) x r
    (coeffField M.nu r ω)
  rw [show (1 / 2 : ℝ) / 8 = 1 / 16 by norm_num] at h₂
  have h₃ : FirstOrder.foEnergy (sigmaBar M r) M.nu (cube x r) F.grad ≤ 3 * vecNorm ζ :=
    h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [hε, he]) (vecNorm_nonneg _))
  have h := cubeOscillation_sub_le_excess_add x r hw F.memL2 hmin 0
  simp only [affineEval, zero_add] at h
  refine h.trans (add_le_add le_rfl (h₁.trans ?_))
  calc _ ≤ C * (cubeError M r x r (1 / 32) ω * (3 * vecNorm ζ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hε h₃ (FirstOrder.foEnergy_nonneg _ _ _ _)
          (hε₀.trans hε)) hC.le
    _ = _ := by ring

end ScalarMultifractal.Dimension.Local
