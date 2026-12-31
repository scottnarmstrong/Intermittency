module

public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import Mathlib.Probability.Martingale.Basic
import IntermittentField.Inviscid.Cell.Cover
import LagrangianIntermittency.Cubes.MaxPrinciple.Bound
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Process.Dirichlet.Axis
import LagrangianIntermittency.Sobolev.Square.Equation
import SpontaneousStochasticity.Viscous.Exist.Representative
import SpontaneousStochasticity.Viscous.Stopped.OccupationSplit

/-!
# The increment `u(X_{t∧T}) - u(X_0)` (Proposition 4.4(d), clauses (i) and (ii), 07:46)

For `u = u_m[ξ]` (`continuousSolution`) and `T = T(□_m)`: `|u| ≤ ½√d 3^m |ξ|` on the closed cube,
hence `|𝖬| ≤ √d 3^m` for `|ξ| = 1`, and `𝖬` is a martingale under `𝖯^x_ω` for every `x ∈ □_m`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling DivergenceFormProcess.Form Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace LagrangianIntermittency.Process

variable {d : ℕ}

/-- `|u_m[ξ]| ≤ ½√d 3^m |ξ|` at every point of the closed cube, for every sample. -/
theorem ljmartA_abs_continuousSolution_le (M : ABKModel d) (m : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) {x : Vec d} (hx : x ∈ closure (cube (0 : Vec d) m)) :
    |continuousSolution M m ξ ω x| ≤ Real.sqrt d / 2 * (3 : ℝ) ^ m * Book.Ch02.vecNorm ξ := by
  have := neZero_of_model M
  obtain ⟨hc, -, hae⟩ := Paths.isContinuousRep_continuousSolution M m ξ ω
  set u := continuousSolution M m ξ ω
  set B := Real.sqrt d / 2 * (3 : ℝ) ^ m * Book.Ch02.vecNorm ξ
  have hmin : (fun y ↦ min |u y| B) =ᵐ[volume.restrict (cube (0 : Vec d) m)] fun y ↦ |u y| := by
    filter_upwards [hae, limax_abs_solutionFun_le M m ξ ω] with y h1 h2
    exact min_eq_left (h1 ▸ h2)
  have heq := Measure.eqOn_open_of_ae_eq hmin (cube_isDomain (0 : Vec d) m).1
    (hc.abs.min continuous_const).continuousOn hc.abs.continuousOn
  exact le_on_closure (f := fun y ↦ |u y|) (g := fun _ ↦ B)
    (fun y hy ↦ by
      have h : min |u y| B = |u y| := heq hy
      exact h ▸ min_le_right _ _) hc.abs.continuousOn continuousOn_const hx

/-- Strictly before the stopped time `t ∧ T(U)` the path is in `U`. -/
theorem ljmartA_mem_of_lt_stoppedTime {U : Set (Vec d)} {t s : ℝ≥0} {p : ContinuousPath (Vec d)}
    (hs : s < stoppedTime U t p) : p s ∈ U :=
  ContinuousPath.mem_of_lt_exitTime U p s ((ENNReal.coe_lt_coe.2 hs).trans_le
    (ENNReal.coe_toNNReal_le_self.trans (min_le_right _ _)))

/-- A path which starts outside `U` is stopped at time `0`. -/
theorem ljmartA_stoppedTime_eq_zero {U : Set (Vec d)} {p : ContinuousPath (Vec d)}
    (hp : p 0 ∉ U) (t : ℝ≥0) : stoppedTime U t p = 0 :=
  nonpos_iff_eq_zero.1 (not_lt.1 fun h ↦ hp (ljmartA_mem_of_lt_stoppedTime h))

/-- A path which starts in `U` is in the closure of `U` at the stopped time. -/
theorem ljmartA_stopped_mem_closure {U : Set (Vec d)} {p : ContinuousPath (Vec d)}
    (hp : p 0 ∈ U) (t : ℝ≥0) : p (stoppedTime U t p) ∈ closure U := by
  set s := stoppedTime U t p with hs
  rcases eq_or_ne s 0 with h0 | h0
  · rw [h0]
    exact subset_closure hp
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
  refine mem_closure_of_tendsto (b := 𝓝[<] s) (f := fun r ↦ p r)
    ((map_continuous p).continuousWithinAt) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ljmartA_mem_of_lt_stoppedTime hr

/-- **Proposition 4.4(d), clause (i)**: `|𝖬| ≤ √d 3^m` on every path. -/
theorem ljmartA_abs_pathIncrement_le (M : ABKModel d) (m : ℤ) {ξ : Vec d}
    (hξ : Book.Ch02.vecNorm ξ = 1) (ω : ℤ → ShellField d) (t : ℝ≥0) (p : ContinuousPath (Vec d)) :
    |pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t p| ≤ Real.sqrt d * (3 : ℝ) ^ m := by
  unfold pathIncrement
  by_cases hp : p 0 ∈ cube (0 : Vec d) m
  · have h1 := ljmartA_abs_continuousSolution_le M m ξ ω (ljmartA_stopped_mem_closure hp t)
    have h2 := ljmartA_abs_continuousSolution_le M m ξ ω (subset_closure hp)
    rw [hξ, mul_one] at h1 h2
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  · rw [ljmartA_stoppedTime_eq_zero hp, sub_self, abs_zero]
    positivity

/-- For `ω ∈ Ω_♮` the path starts at `x`, `𝖯^x_ω`-almost surely. -/
theorem ljmartA_ae_start (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (x : Vec d) :
    ∀ᵐ p ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure, p 0 = x := by
  obtain ⟨_, hM⟩ := ((cutoffDiffusion_spec hd hγ ν m ω).1 hω).1.1
  exact (mem_ae_iff_prob_eq_one ((ContinuousPath.measurable_coordinateProcess 0)
    (measurableSet_singleton x))).mpr (hM.2.2.1 x)

/-- **Proposition 4.4(d), clause (ii)**: `𝖬` is a martingale under `𝖯^x_ω`, `x ∈ □_m`. -/
theorem ljmartA_martingale (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (ξ : Vec d) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) m) :
    Martingale (fun t p ↦ pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t p)
      ContinuousPath.canonicalFiltration
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure := by
  have : NeZero d := ⟨by omega⟩
  have hQ : cube (0 : Vec d) m = openCube 0 ((3 : ℝ) ^ m) :=
    IntermittentField.ivcell_cube_eq_openCube 0 m
  obtain ⟨hc, hoff, -⟩ := Paths.isContinuousRep_continuousSolution M m ξ ω
  set u := continuousSolution M m ξ ω with hu
  have key : ∃ u1 : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ m)), u1.toFun = u ∧
      IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun (openCube 0 ((3 : ℝ) ^ m))
        (fun _ ↦ 0) u1 ∧
      ∃ v : H10Function (openCube (0 : Vec d) ((3 : ℝ) ^ m)),
        ∀ y, u1.toFun y = vecDot ξ y + v.toH1Function.toFun y := by
    rw [← hQ]
    obtain ⟨u1, hu1, -, hsol⟩ := Sobolev.ljsq_exists_h1 M m ξ ω
    obtain ⟨v, hv, -⟩ := Sobolev.ljsq_exists_h10_sub M m ξ ω
    exact ⟨u1, hu1, hsol, v, fun y ↦ by rw [hu1, hv]; ring⟩
  obtain ⟨u1, hu1, hsol, v, hv⟩ := key
  rw [hQ] at hx hoff ⊢
  have hcd : ContDiff ℝ (⊤ : ℕ∞) fun y : Vec d ↦ vecDot ξ y := by
    unfold vecDot
    fun_prop
  obtain ⟨W, hWc, hWg, hWw, hdyn⟩ := ljdir_axis hd hγ M m hω 0 (r := (3 : ℝ) ^ m) (by positivity)
    0 (fun y ↦ vecDot ξ y) hcd u1
    ⟨v, ae_of_all _ hv⟩ (by simpa using hsol)
  have hWu : W = u := by
    funext y
    by_cases hy : y ∈ openCube (0 : Vec d) ((3 : ℝ) ^ m)
    · exact Measure.eqOn_open_of_ae_eq (hu1 ▸ hWw)
        (Viscous.viscousCube_domain _ _).isOpen hWc.continuousOn hc.continuousOn hy
    · rw [hWg y hy, hoff y hy]
  have hmart := (hdyn x hx).2
  simp only [hWu, BoundedContinuousFunction.coe_zero, Pi.zero_apply, dite_eq_ite, ite_self,
    integral_zero, add_zero] at hmart
  set μ := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure with hμ
  have h0 : StronglyMeasurable[ContinuousPath.canonicalFiltration (alpha := Vec d) ⊥]
      fun p : ContinuousPath (Vec d) ↦ u (p 0) := by
    have h := hmart.stronglyAdapted 0
    have h' : ∀ p : ContinuousPath (Vec d),
        stoppedTime (openCube 0 ((3 : ℝ) ^ m)) 0 p = 0 := fun p ↦ by simp [stoppedTime]
    simpa only [h'] using h
  have hint : Integrable (fun p : ContinuousPath (Vec d) ↦ u (p 0)) μ :=
    (integrable_const (u x)).congr
      ((ljmartA_ae_start hd hγ _ m hω x).mono fun p hp ↦ (congrArg u hp).symm)
  exact hmart.sub (martingale_const_fun _ _ h0 hint)

end LagrangianIntermittency.Process
