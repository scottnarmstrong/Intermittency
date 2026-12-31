module

public import SpontaneousStochasticity.Pathtest.Separation
public import SpontaneousStochasticity.Pathtest.KilledError
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UrysohnsLemma

/-! # Countable compactly supported data and the open-cube adapter -/

public section

namespace SpontaneousStochasticity.Pathtest

open Homogenization MarkovProcess MeasureTheory Set Filter
open scoped BoundedContinuousFunction ZeroAtInfty Topology

variable {d k : ℕ}

private noncomputable def pathTest_extendAtInfinity (f : C₀(Vec d, ℝ)) :
    C(OnePoint (Vec d), ℝ) :=
  OnePoint.continuousMapMk f.toContinuousMap 0 (by
    rw [coclosedCompact_eq_cocompact]
    exact f.zero_at_infty')

private theorem isometry_pathTest_extendAtInfinity :
    Isometry (pathTest_extendAtInfinity (d := d)) := by
  apply Isometry.of_dist_eq
  intro f g
  apply le_antisymm
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro x
    induction x using OnePoint.rec with
    | infty => exact dist_self (0 : ℝ) ▸ dist_nonneg
    | coe x => exact BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) x
  · apply (BoundedContinuousFunction.dist_le (f := f.toBCF) (g := g.toBCF) dist_nonneg).mpr
    intro x
    exact ContinuousMap.dist_apply_le_dist (f := pathTest_extendAtInfinity f)
      (g := pathTest_extendAtInfinity g) (x : OnePoint (Vec d))

private theorem pathTest_secondCountableData : SecondCountableTopology C₀(Vec d, ℝ) := by
  let e : OnePoint (Vec d) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Vec])
  let : SecondCountableTopology (OnePoint (Vec d)) := e.secondCountableTopology
  exact isometry_pathTest_extendAtInfinity.isEmbedding.secondCountableTopology

private theorem pathTest_denseCompactSupport :
    Dense {f : C₀(Vec d, ℝ) | HasCompactSupport f} := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hsmall : ∀ᶠ x in cocompact (Vec d), ‖f x‖ < ε / 2 := by
    have hlim : Tendsto (fun x ↦ f x) (cocompact (Vec d)) (𝓝 0) := f.zero_at_infty'
    simpa only [Metric.mem_ball, dist_zero_right] using
      hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))
  obtain ⟨K, hK, hsmallK⟩ := mem_cocompact.mp hsmall
  obtain ⟨u, hu, _, huc, hurange⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  have hc : HasCompactSupport (fun x ↦ u x * f x) := huc.mul_right
  let g : C₀(Vec d, ℝ) :=
    { toFun := fun x ↦ u x * f x
      continuous_toFun := u.continuous.mul f.toContinuousMap.continuous
      zero_at_infty' := by
        have he := (hasCompactSupport_iff_eventuallyEq.mp hc).symm
        rw [coclosedCompact_eq_cocompact] at he
        exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (he.mono fun _ hx ↦ hx) }
  refine ⟨g, hc, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (BoundedContinuousFunction.dist_le (f := f.toBCF) (g := g.toBCF) (half_pos hε).le).mpr
  intro x
  change dist (f x) (u x * f x) ≤ ε / 2
  by_cases hx : x ∈ K
  · simp only [show u x = 1 from hu hx, one_mul, dist_self]
    exact (half_pos hε).le
  · have hh : ‖f x‖ < ε / 2 := hsmallK hx
    rw [dist_eq_norm, ← one_sub_mul, norm_mul, Real.norm_eq_abs (1 - u x),
      abs_of_nonneg (sub_nonneg.mpr (hurange x).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 (hurange x).1)).trans hh.le

/-- The spatial test family in the paper can be chosen countable, compactly supported and
dense for the uniform norm of `C₀(ℝᵈ)`. -/
theorem exists_countable_dense_pathTestData (d : ℕ) :
    ∃ V : Set C₀(Vec d, ℝ), V.Countable ∧ Dense V ∧ ∀ f ∈ V, HasCompactSupport f := by
  let : SecondCountableTopology C₀(Vec d, ℝ) := pathTest_secondCountableData
  obtain ⟨V, hV, hcount, hdense⟩ := (pathTest_denseCompactSupport (d := d)).exists_countable_dense_subset
  exact ⟨V, hcount, hdense, fun _ hf ↦ hV hf⟩

/-- The whole-space test as a bounded continuous function, for weak convergence of laws. -/
@[expose] noncomputable def pathTestBCF (lam : Fin k → ℝ) (hlam : ∀ i, 0 < lam i)
    (f : Fin k → Vec d →ᵇ ℝ) : ContinuousPath (Vec d) →ᵇ ℝ where
  toFun := pathTest lam f
  continuous_toFun := continuous_pathTest lam hlam f
  map_bounded' :=
    ⟨2 * ∏ i, ‖f i‖ / lam i, fun w v ↦ by
      rw [dist_eq_norm, two_mul]
      exact (norm_sub_le _ _).trans
        (add_le_add (norm_pathTest_le lam hlam f w) (norm_pathTest_le lam hlam f v))⟩

/-- Killed path tests on the cubes are Borel. -/
theorem measurable_killedPathTest_openCube (z : Vec d) (r : ℝ) (lam : Fin k → ℝ)
    (f : Fin k → openCube z r →ᵇ ℝ) :
    Measurable (killedPathTest (openCube z r) lam f) :=
  measurable_killedPathTest (isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)) lam f

end SpontaneousStochasticity.Pathtest
