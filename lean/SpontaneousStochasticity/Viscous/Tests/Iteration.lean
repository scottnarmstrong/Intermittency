module

public import SpontaneousStochasticity.Viscous.Tests.Basic
public import SpontaneousStochasticity.Viscous.Tests.Cube
import SpontaneousStochasticity.Viscous.Tests.Gaps
import SpontaneousStochasticity.Viscous.Tests.Restart
import MarkovProcess.Path.ExitTimeShift

/-! # The expected killed test is the iterated cube resolvent -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set Pathtest
open scoped BoundedContinuousFunction NNReal ENNReal

variable {d : ℕ} [NeZero d] {gamma : ℝ} {hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32}
  {j : OmegaReg d gamma} {nu : {v : ℝ // 0 < v}} (hd : 2 ≤ d)

omit [NeZero d] in
private theorem restrictCubeContinuous_eval (z : Vec d) (r : ℝ) (v : C(Vec d, ℝ))
    (y : openCube z r) : restrictCubeContinuous z r v y = v y := by
  simp only [restrictCubeContinuous, BoundedContinuousFunction.coe_compContinuous,
    Function.comp_apply, BoundedContinuousFunction.mkOfCompact_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk]

open Classical in
/-- The expected test for cube data equals the continuous Dirichlet iterate. -/
theorem integral_viscousKilledPathTest_cube {L : Vec d → PathLaw d}
    (hL : IsViscousPathFamily hgamma j nu L) (z : Vec d) {r : ℝ} (hr : 0 < r)
    {x : Vec d} (hx : x ∈ openCube z r) {k : ℕ}
    (lam : Fin k → PositiveShift) (f : Fin k → openCube z r →ᵇ ℝ) :
    (∫ w, killedPathTest (openCube z r) (fun i ↦ lam i) f w ∂(L x).toMeasure) =
      viscousCubeIterate hd hgamma j nu z hr (List.ofFn fun i ↦ (lam i, f i)) x := by
  let Q := openCube z r
  have hQ : IsOpen Q := (viscousCube_domain z r).isOpen
  obtain ⟨K, hM⟩ := hL.1
  induction k generalizing x with
  | zero =>
    rw [List.ofFn_zero, viscousCubeIterate]
    have hstart : ∀ᵐ w ∂(L x).toMeasure, (w : ContinuousPath (Vec d)) 0 = x :=
      (mem_ae_iff_prob_eq_one ((ContinuousPath.measurable_coordinateProcess 0)
        (measurableSet_singleton x))).mpr (hM.2.2.1 x)
    change (∫ w, killedPathTest Q (fun i ↦ lam i) f w ∂(L x).toMeasure) = 1
    calc
      _ = ∫ _w, (1 : ℝ) ∂(L x).toMeasure :=
        integral_congr_ae (hstart.mono fun w hw ↦
          viscousKilledPathTest_empty z r hQ _ f w (by rwa [hw]))
      _ = _ := by simp
  | succ k ih =>
    let F := killedPathTest Q (fun i : Fin k ↦ lam i.succ) (fun i ↦ f i.succ)
    let v := viscousCubeIterate hd hgamma j nu z hr
      (List.ofFn fun i : Fin k ↦ (lam i.succ, f i.succ))
    let g := f 0 * restrictCubeContinuous z r v
    rw [List.ofFn_succ, viscousCubeIterate]
    change _ = viscousCubeRep hgamma j nu hd z hr (lam 0) (lam 0).property.le
      (extendCubeDatum Q g) (measurable_extendCubeDatum z r g)
      (abs_extendCubeDatum_le_norm z r g) x
    rw [viscousCubeRep_eq_competitor_occupation hd hL z hr _ _ g hx,
      integral_viscous_cubeOccupation_swap z r hQ (lam 0) g (L x),
      integral_killedPathTest_firstGap z r hQ lam f (L x)]
    apply integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    let a := Real.exp (-((lam 0 : ℝ)) * t)
    let W (y : Vec d) := a * extendCubeDatum Q (f 0) y
    have hW : Measurable W := measurable_const.mul (measurable_extendCubeDatum z r (f 0))
    have hWb (y : Vec d) : ‖W y‖ ≤ a * ‖f 0‖ := by
      change ‖a * extendCubeDatum Q (f 0) y‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs a, abs_of_nonneg (show 0 ≤ a from (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (abs_extendCubeDatum_le_norm z r (f 0) y) (Real.exp_pos _).le
    refine (integral_viscous_restart_before_exit hM hQ x t.toNNReal
      (F := F) (measurable_killedPathTest hQ _ _) (norm_viscousKilledPathTest_le z r _ _)
      hW hWb).trans ?_
    apply integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    rw [show (↑t.toNNReal : ℝ≥0∞) = ENNReal.ofReal t from rfl]
    dsimp only [Q]
    by_cases hw : ENNReal.ofReal t < ContinuousPath.exitTime (openCube z r) w
    · have hy : w t.toNNReal ∈ openCube z r := ContinuousPath.mem_of_lt_exitTime _ w _ hw
      have hi : (∫ v', F v' ∂(L (w t.toNNReal)).toMeasure) = v (w t.toNNReal) :=
        ih hy (fun i ↦ lam i.succ) (fun i ↦ f i.succ)
      simp only [hw, ite_true, hi, W, Q, extendCubeDatum_apply, dite_eq_left hy, g,
        BoundedContinuousFunction.mul_apply, restrictCubeContinuous_eval, a, mul_assoc]
    · simp only [hw, ite_false]

/-- Ambient tests use their bounded continuous restrictions as cube data. -/
theorem integral_viscousPathTest_cube {L : Vec d → PathLaw d}
    (hL : IsViscousPathFamily hgamma j nu L) (z : Vec d) {r : ℝ} (hr : 0 < r)
    {x : Vec d} (hx : x ∈ openCube z r) {k : ℕ}
    (lam : Fin k → PositiveShift) (f : Fin k → Vec d →ᵇ ℝ) :
    (∫ w, viscousPathTest (openCube z r) lam f w ∂(L x).toMeasure) =
      viscousCubeIterate hd hgamma j nu z hr
        (List.ofFn fun i ↦ (lam i, restrictBCF (openCube z r) (f i))) x :=
  integral_viscousKilledPathTest_cube hd hL z hr hx lam _

end SpontaneousStochasticity.Viscous
