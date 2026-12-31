module

public import SpontaneousStochasticity.Brown.Representative
public import SpontaneousStochasticity.Viscous.Exist.Occupation
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import Mathlib.Topology.TietzeExtension

/-!
# The scalar Dirichlet representative and its ambient extension

Bounded continuous cube data define a scalar load in the Sobolev equation.
The continuous representative extends by zero across the boundary.
-/

public section

namespace SpontaneousStochasticity.Brown

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent Set Viscous
open ZeroTraceSobolev
open scoped ENNReal BoundedContinuousFunction

variable {d : ℕ}

theorem brownianCubeData_continuousOn (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ) :
    ContinuousOn (extendCubeDatum (openCube z r) f) (openCube z r) := by
  apply continuousOn_iff_continuous_domRestrict.2
  exact f.continuous.congr fun x => (domainExtension_of_mem x.property).symm

theorem brownianCubeData_memLp_top (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ) :
    MemLp (extendCubeDatum (openCube z r) f) ∞ (volume.restrict (openCube z r)) :=
  memLp_top_of_bound (measurable_extendCubeDatum z r f).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using abs_extendCubeDatum_le_norm z r f x)

theorem brownianCubeData_memLp_two (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ) :
    MemLp (extendCubeDatum (openCube z r) f) 2 (volume.restrict (openCube z r)) := by
  let : IsFiniteMeasure (volume.restrict (openCube z r)) :=
    (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  exact (brownianCubeData_memLp_top z r f).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)

/-- The quotient load associated to a bounded continuous cube datum. -/
@[expose] noncomputable def brownianCubeLoad (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ) :
    ScalarL2 (openCube z r) :=
  (brownianCubeData_memLp_two z r f).toLp (extendCubeDatum (openCube z r) f)

theorem brownianCubeLoad_memLp_top (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ) :
    MemLp (brownianCubeLoad z r f) ∞ (volume.restrict (openCube z r)) :=
  (brownianCubeData_memLp_top z r f).ae_eq
    (brownianCubeData_memLp_two z r f).coeFn_toLp.symm

variable [NeZero d]

/-- The selected closed-cube representative has a continuous zero extension
and an honest Sobolev lift solving the equation with the original datum. -/
theorem brownianDirichletRep_exists_zeroExtension (hd : 2 ≤ d) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (sigma : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : openCube z r →ᵇ ℝ) :
    let Q := openCube z r
    let v := brownianDirichletRep hd z hr sigma hlam (brownianCubeLoad z r f)
      (brownianCubeLoad_memLp_top z r f)
    ∃ (u : H10Function Q) (w : Vec d → ℝ), Continuous w ∧ HasCompactSupport w ∧
      (∀ y ∉ Q, w y = 0) ∧ (∀ y (hy : y ∈ Q), w y = v ⟨y, subset_closure hy⟩) ∧
      u.toH1Function.toFun =ᵐ[volume.restrict Q] w ∧
      IsScalarForcedWeakSolution (fun _ => sigma.1 • (1 : Mat d)) Q
        (fun y => extendCubeDatum Q f y - lam * u.toH1Function.toFun y) u.toH1Function := by
  intro Q v
  let hQ := killed_openCube_domain z r
  let f₂ := brownianCubeLoad z r f
  let W := brownianDirichlet z r sigma hlam f₂
  have hv := (brownianDirichletRep_spec hd z hr sigma hlam f₂
    (brownianCubeLoad_memLp_top z r f) v).2 rfl
  obtain ⟨e, he⟩ := ContinuousMap.exists_restrict_eq (s := closure Q) isClosed_closure v
  have heval (y : Vec d) (hy : y ∈ closure Q) : e y = v ⟨y, hy⟩ :=
    DFunLike.congr_fun he ⟨y, hy⟩
  let w := Q.indicator (e : Vec d → ℝ)
  have hwc : Continuous w := by
    refine continuous_indicator ?_ e.continuous.continuousOn
    intro y hy
    exact (heval y hy.1).trans (hv.1 ⟨y, hy.1⟩ (by
      change y ∉ Q
      rw [frontier, hQ.isOpen.interior_eq] at hy
      exact hy.2))
  have hwcpt : HasCompactSupport w :=
    hQ.isBoundedDomain.isBounded.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono support_indicator_subset)
  have hwval (y : Vec d) (hy : y ∈ Q) : w y = v ⟨y, subset_closure hy⟩ :=
    (indicator_of_mem hy (⇑e)).trans (heval y (subset_closure hy))
  obtain ⟨u, hClass⟩ := killed_exists_h10_lift hQ W
  have hWeak := (brownianDirichlet_weak_iff z r sigma hlam f₂ W).2 rfl
  rw [← hClass] at hWeak
  refine ⟨u, w, hwc, hwcpt, fun y hy => indicator_of_notMem hy _, hwval, ?_, ?_⟩
  · have hae := hv.2
    change ∀ᵐ y ∂volume.restrict Q, ∀ hy : y ∈ closure Q, toL2 W y = v ⟨y, hy⟩ at hae
    rw [← hClass, toL2_ofH10Function] at hae
    filter_upwards [hae, u.toH1Function.coeFn_toScalarL2, ae_restrict_mem hQ.isOpen.measurableSet]
      with y h1 h2 hy
    exact h2.symm.trans ((h1 (subset_closure hy)).trans (hwval y hy).symm)
  · apply ((killed_weak_lift_iff hQ f₂ u).1 hWeak).congr_datum
    filter_upwards [(brownianCubeData_memLp_two z r f).coeFn_toLp] with y hy
    exact congrArg (· - lam * u.toH1Function.toFun y) hy.symm

end SpontaneousStochasticity.Brown
