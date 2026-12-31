module

public import AZCondensed.Local.ShellB.Independence
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.freshSolutionFun
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.homogenizationError
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.NormalizedEnergy
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Frozen.eq_solution_iff

/-! The auxiliary window, gradient size and total error of the fresh-shell comparison. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ}

/-- The remainder after subtracting the fresh response and the excess affine
slope in the comparison on the surrounding cube, in Lemma 7.1. -/
@[expose] noncomputable def shellComparisonRemainder (M : ABKModel d)
    (z : Vec d) (m : ℤ) (gap : ℕ) (ω : ℤ → ShellField d) (η ξ : Vec d) (x : Vec d) : ℝ :=
  harmonicCubeFun M z m ω η x - freshSolutionFun M z m gap ω ξ x - vecDot (η - ξ) x

/-- The affine slopes cancel in the fresh-shell remainder. -/
theorem shellComparisonRemainder_eq_sub_corrections (M : ABKModel d) (z : Vec d) (m : ℤ)
    (gap : ℕ) (ω : ℤ → ShellField d) (η ξ : Vec d) :
    haveI := neZero_of_model M
    let W := cube z m
    let hW : IsOpen W ∧ Bornology.IsBounded W :=
      ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
    let U := solutionZeroTrace W hW (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω hW.2) η 0
    let V := freshSolutionZeroTrace M z m gap ω ξ
    shellComparisonRemainder M z m gap ω η ξ =
      fun y ↦ ZeroTraceSobolev.toL2 U y - ZeroTraceSobolev.toL2 V y := by
  intro W hW U V
  funext y
  change (vecDot η y + ZeroTraceSobolev.toL2 U y) -
    (vecDot ξ y + ZeroTraceSobolev.toL2 V y) - vecDot (η - ξ) y = _
  simp only [sub_eq_add_neg, vecDot_add_left, vecDot_neg_left]
  ring

/-- An interior center and a strict decrease in scale give containment. -/
theorem cube_subset_of_mem_inner_two {x z : Vec d} {i m : ℤ}
    (hx : x ∈ cube z (m - 2)) (hi : i < m) : cube x i ⊆ cube z m := by
  apply (Prelim.cube_subset_cube_iff hi.le x z).2
  have hn : ‖x - z‖ ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ (m - 2) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (Prelim.mem_cube_iff_coord.mp hx a).le
  have hi' : (3 : ℝ) ^ i ≤ 3 ^ (m - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)] at hn hi'
  norm_num at hn hi'
  linarith [zpow_pos (by norm_num : (0 : ℝ) < 3) m]

/-- The center and scale of the larger window used for the Poisson correction. -/
@[expose] def freshComparisonWindow (z x : Vec d) (m i : ℤ) : Vec d × ℤ :=
  if i ≤ m - 2 then (x, i + 1) else (z, m)

theorem freshComparisonWindow_subset (z x : Vec d) (m i : ℤ)
    (hx : x ∈ cube z (m - 2)) :
    cube (freshComparisonWindow z x m i).1 (freshComparisonWindow z x m i).2 ⊆ cube z m := by
  unfold freshComparisonWindow
  split_ifs with h
  · exact cube_subset_of_mem_inner_two hx (by omega)
  · exact le_rfl

/-- The unit coefficient satisfies the ellipticity predicate. -/
theorem isUniformlyElliptic_unit (S : Set (Vec d)) :
    IsUniformlyElliptic S (fun _ ↦ (1 : Mat d)) := by
  refine ⟨fun i j ↦ memLp_top_const ((1 : Mat d) i j), 1, zero_lt_one, ae_of_all _ fun _ v ↦ ?_⟩
  rw [one_mul, show matVecMul (1 : Mat d) v = v from Matrix.one_mulVec v]
  exact le_rfl

/-- The zero-trace Poisson solve `Δw = div F`, with the sign converted to
the Dirichlet map convention from Lemma 2.3. -/
@[expose] noncomputable def shellComparisonPoisson [NeZero d] {S : Set (Vec d)}
    (hS : IsOpen S ∧ Bornology.IsBounded S) (F : VectorL2 S) : ZeroTraceSobolev S :=
  solutionZeroTrace S hS (fun _ ↦ (1 : Mat d)) (isUniformlyElliptic_unit S) 0 (-F)

/-- The defining weak equation of the Poisson solve. -/
theorem shellComparisonPoisson_eq_iff [NeZero d] {S : Set (Vec d)}
    (hS : IsOpen S ∧ Bornology.IsBounded S) (F : VectorL2 S) (w : ZeroTraceSobolev S) :
    w = shellComparisonPoisson hS F ↔ IsWeakSolution S (fun _ ↦ (1 : Mat d)) 0 (-F) w :=
  eq_solution_iff S hS _ (isUniformlyElliptic_unit S) 0 (-F) w

/-- The gradient of the affine Dirichlet solution is square-integrable. -/
theorem memVectorL2_harmonicCubeGrad (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (η : Vec d) :
    MemVectorL2 (cube z m) (harmonicCubeGrad M z m ω η) := by
  have : IsFiniteMeasure (volumeMeasureOn (cube z m)) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain z m).2.1.measure_lt_top.ne
  exact (memVectorL2_const (U := cube z m) η).add (Lp.memLp _)

/-- The part of the solution on the larger window with zero trace, so that
its subtraction from `U` gives the harmonic replacement. -/
@[expose] noncomputable def freshComparisonHarmonicDefect (M : ABKModel d)
    (z x : Vec d) (m i : ℤ) (hx : x ∈ cube z (m - 2))
    (ω : ℤ → ShellField d) (η : Vec d) :
    let q := freshComparisonWindow z x m i
    ZeroTraceSobolev (cube q.1 q.2) :=
  letI : NeZero d := neZero_of_model M
  let q := freshComparisonWindow z x m i
  let Q := cube q.1 q.2
  let hQ : IsOpen Q ∧ Bornology.IsBounded Q :=
    ⟨(Model.cube_isDomain q.1 q.2).1, (Model.cube_isDomain q.1 q.2).2.1⟩
  let G := harmonicCubeGrad M z m ω η
  have hG : MemVectorL2 Q G := (memVectorL2_harmonicCubeGrad M z m ω η).mono_measure
    (Measure.restrict_mono_set _ (freshComparisonWindow_subset z x m i hx))
  shellComparisonPoisson hQ (hG.toLp G)

/-- `X_Q` for the larger window in the proof of Lemma 7.1. -/
@[expose] noncomputable def freshComparisonGradientSize
    (M : ABKModel d) (z x : Vec d) (m i L : ℤ) (ω : ℤ → ShellField d) (η : Vec d) : ℝ :=
  let q := freshComparisonWindow z x m i
  1 + Real.sqrt (M.nu / sigmaBar M L) *
    vectorNormalizedL2On (cube q.1 q.2) (harmonicCubeGrad M z m ω η)

/-- `Z` in the proof of Lemma 7.1. The residual of `U` is read from the zero-trace solution driven
by `∇U` on the larger window. -/
@[expose] noncomputable def freshComparisonError (M : ABKModel d) (J : ℕ)
    (z x : Vec d) (m i L : ℤ) (hx : x ∈ cube z (m - 2))
    (ω : ℤ → ShellField d) (η ξ : Vec d) : ℝ :=
  let q := freshComparisonWindow z x m i
  let Q := cube q.1 q.2
  let U := harmonicCubeFun M z m ω η
  let a : CoeffField d := fun y ↦ coeffField M.nu L ω y
  let maxError (c : Vec d) (k : ℤ) :=
    ⨆ j : {j // j ∈ cellIndex d L k},
      homogenizationError (c + (3 : ℝ) ^ L • fun a ↦ (j.1 a : ℝ)) L (1 / (J : ℝ)) a (sigmaBar M L)
  let r := freshComparisonHarmonicDefect M z x m i hx ω η
  freshShellDerivativeNorm M z L m ω + max (maxError q.1 q.2) (maxError x i) +
    euclideanNorm (η - ξ) + oscillationScaled q.2 Q (fun y ↦ U y - vecDot η y) +
    (3 : ℝ) ^ (-q.2) * normalizedL2On Q (ZeroTraceSobolev.toL2 r)

end AZCondensed.Local
