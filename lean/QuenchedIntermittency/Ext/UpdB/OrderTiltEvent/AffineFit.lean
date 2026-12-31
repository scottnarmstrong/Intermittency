module

public import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
public import AnomalousScaling.TwoLevel.Defs.Pythagoras
public import AnomalousScaling.Frozen.Defs.affineSlope
import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # The affine fit of a function with small gradient

Section 11, Step 6c. The Poincaré inequality on a cube controls the normalized oscillation, the
slope of the best affine fit and the affine excess by the averaged square of the gradient.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ} [NeZero d]

/-- The Poincaré inequality on a cube, in the normalized `L²` norms. -/
theorem exists_cubeOscillation_le_grad (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Vec d) (i : ℤ) (u : H1Function (cube x i)),
      cubeOscillation (cube x i) i u.toFun ≤
        C * normalizedL2On (cube x i) (fun y ↦ vecNorm (u.grad y)) := by
  refine ⟨unitMeanZeroPoincareConst d * d,
    mul_nonneg (unitMeanZeroPoincareConst_nonneg d) d.cast_nonneg, fun x i u ↦ ?_⟩
  have key (W : Set (Vec d)) (hW : W = axisCube (fun k ↦ x k - (1 / 2 : ℝ) * (3 : ℝ) ^ i) (3 ^ i))
      (w : H1Function W) : normalizedL2On W (fun y ↦ w.toFun y - volumeAverage W w.toFun) ≤
        unitMeanZeroPoincareConst d * 3 ^ i * d * normalizedL2On W (fun y ↦ vecNorm (w.grad y)) := by
    subst hW
    have e (p : Vec d) : vecNorm p = euclideanNorm p :=
      (sq_eq_sq₀ (vecNorm_nonneg _) (euclideanNorm_nonneg _)).1
        (by rw [euclideanNorm_sq, vecNorm_sq_eq_vecNormSq])
    simp only [e]
    exact normalizedL2On_axisCube_sub_average_le_vectorGradient _ (zpow_pos three_pos i) w
  refine (mul_le_mul_of_nonneg_left (key (cube x i) (image_add_openCubeSet_eq_axisCube x i) u)
    (zpow_nonneg zero_le_three _)).trans_eq ?_
  rw [zpow_neg]
  field_simp

/-- The slope of the best affine fit on a cube and the affine excess are controlled by the averaged
square of the gradient. -/
theorem exists_affineFit_le_grad (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Vec d) (i : ℤ) (u : H1Function (cube x i)),
      vecNorm (affineSlope (cube x i) (cube_isDomain x i) (u.memL2.toLp u.toFun)) +
        affineExcessScaled i (cube x i) u.toFun ≤
          C * normalizedL2On (cube x i) (fun y ↦ vecNorm (u.grad y)) := by
  obtain ⟨C, hC, h⟩ := exists_cubeOscillation_le_grad d
  refine ⟨15 * C, by positivity, fun x i u ↦ ?_⟩
  have h₁ := h x i u
  have h₂ := osa_vecNorm_affineSlope_le x i u.memL2
  have h₃ : affineExcessScaled i (cube x i) u.toFun ≤ cubeOscillation (cube x i) i u.toFun := by
    refine (mul_le_mul_of_nonneg_left (affineExcessRaw_le_affineDistOn (cube x i) u.toFun
      (volumeAverage (cube x i) u.toFun) 0) (zpow_pos three_pos _).le).trans_eq ?_
    simp only [affineDistOn, affineEval, vecDot_zero_left, add_zero, cubeOscillation]
  linarith only [h₁, h₂, h₃]

end QuenchedIntermittency.OrderTiltEvent
