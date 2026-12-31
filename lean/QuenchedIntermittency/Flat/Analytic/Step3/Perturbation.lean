module

public import QuenchedIntermittency.Flat.Analytic.Setup.Operators
public import AnomalousScaling.Prelim.Perturb.UnitSkew
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import AnomalousScaling.Prelim.HomogDet.Transport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import IntermittentField.Inviscid.Measure.Total

/-! # The `C²(D̄)` perturbations in the unit-cube weak-derivative carrier

The derivatives in `SkewC2` triple give the ABK26 perturbation and its column divergence on the unit
cube. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Section24
open scoped Matrix.Norms.Elementwise NNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

/-- The extension of a skew triple has Lipschitz first derivative on the open unit cube. -/
theorem qiflatS3_skew_regularity (h : SkewC2 d) :
    IsSkewW2Infty (openCubeSet (originCube d 0)) (extendCube h.1.1) := by
  have hD : openCubeSet (originCube d 0) = Metric.ball (0 : Vec d) (1 / 2) :=
    (cube_zero_eq (d := d) (l := 0)).symm.trans IntermittentField.ivmeasA_cube_zero
  rw [hD]
  refine ⟨?_, fun x hx ↦ (h.2.2 x hx).1.differentiableAt, ?_⟩
  · intro x hx
    have hc := Metric.ball_subset_closedBall hx
    simp only [extendCube, hc, ↓reduceDIte]
    exact Matrix.ext fun i j ↦ h.2.1 ⟨x, hc⟩ j i
  let E := Fin d → Fin d → ℝ
  let L : (Fin d → E) →L[ℝ] (Vec d →L[ℝ] E) :=
    ∑ i, (ContinuousLinearMap.smulRightL ℝ (Vec d) E
      (ContinuousLinearMap.proj i)).comp (ContinuousLinearMap.proj i)
  have hL (a : Fin d → E) : L a = gradOfPartials a := by
    change (∑ i, (ContinuousLinearMap.smulRightL ℝ (Vec d) E
      (ContinuousLinearMap.proj i)).comp (ContinuousLinearMap.proj i)) a = _
    rw [sum_apply]
    rfl
  have hderiv (x : Vec d) (hx : x ∈ Metric.ball (0 : Vec d) (1 / 2)) :
      fderiv ℝ (extendCube h.1.1) x = L (extendCube h.1.2.1 x) := by
    have hc := Metric.ball_subset_closedBall hx
    rw [hL]
    simpa only [extendCube, hc, ↓reduceDIte] using (h.2.2 x hx).1.fderiv
  have hbound : ∃ B : ℝ≥0, ∀ (x : Vec d) (hx : x ∈ Metric.ball (0 : Vec d) (1 / 2)),
      ‖gradOfPartials (fun m l ↦ h.1.2.2 ⟨x, Metric.ball_subset_closedBall hx⟩ l m)‖₊ ≤ B := by
    let C : ℝ := d * ‖h.1.2.2‖
    have hC : 0 ≤ C := by positivity
    refine ⟨C.toNNReal, fun x hx ↦ ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hC]
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro v
    rw [gradOfPartials, sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have he (m : Fin d) : ‖fun l ↦ h.1.2.2 ⟨x, Metric.ball_subset_closedBall hx⟩ l m‖ ≤ ‖h.1.2.2‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l ↦ ?_
      exact (norm_le_pi_norm _ m).trans ((norm_le_pi_norm _ l).trans (ContinuousMap.norm_coe_le_norm _ _))
    calc
      _ ≤ ∑ _m : Fin d, ‖v‖ * ‖h.1.2.2‖ := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, norm_smul]
        exact mul_le_mul (norm_le_pi_norm v m) (he m) (norm_nonneg _) (norm_nonneg _)
      _ = C * ‖v‖ := by simp [C, mul_left_comm, mul_comm]
  obtain ⟨B, hB⟩ := hbound
  have hLip : LipschitzOnWith B (extendCube h.1.2.1) (Metric.ball (0 : Vec d) (1 / 2)) := by
    classical
    refine (convex_ball _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun x ↦ if hx : x ∈ Metric.ball (0 : Vec d) (1 / 2) then
        gradOfPartials (fun m l ↦ h.1.2.2 ⟨x, Metric.ball_subset_closedBall hx⟩ l m) else 0) ?_ ?_
    · intro x hx
      rw [dite_eq_left hx]
      exact (h.2.2 x hx).2.hasFDerivWithinAt
    · intro x hx
      rw [dite_eq_left hx]
      exact hB x hx
  refine ⟨‖L‖₊ * B, fun x hx y hy ↦ ?_⟩
  change edist (α := Vec d →L[ℝ] E)
    (fderiv ℝ (extendCube h.1.1) x) (fderiv ℝ (extendCube h.1.1) y) ≤ _
  rw [hderiv x hx, hderiv y hy]
  exact (L.lipschitzWith.comp_lipschitzOnWith hLip) hx hy

/-- A perturbation in `SkewC2 d` gives a unit-cube weak skew field with the same values and
the first derivatives prescribed by the triple on the open cube. -/
theorem qiflatS3_exists_unit_skew (h : SkewC2 d) :
    ∃ H : UnitCubeSkewW2Infinity d,
      H.toLInfSkewMatrixFieldOn.1.1 = extendCube h.1.1 ∧
      ∀ x (hx : x ∈ Metric.ball (0 : Vec d) (1 / 2)) (i : Fin d),
        H.firstDeriv x (basisVec i) = h.1.2.1 ⟨x, Metric.ball_subset_closedBall hx⟩ i := by
  obtain ⟨H, hH, hD, -⟩ := exists_unitCubeSkewW2Infinity (qiflatS3_skew_regularity h)
  refine ⟨H, hH, fun x hx i ↦ ?_⟩
  have hh := DFunLike.congr_fun (h.2.2 x hx).1.fderiv (basisVec i)
  refine (congrArg (fun F ↦ F x (basisVec i)) hD).trans ?_
  refine hh.trans ?_
  change gradOfPartials _ (Pi.single i 1) = _
  rw [gradOfPartials, sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

end QuenchedIntermittency.Flat
