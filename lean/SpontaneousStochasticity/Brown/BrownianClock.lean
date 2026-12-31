module

public import SpontaneousStochasticity.Brown.CubeData
public import SpontaneousStochasticity.Brown.Path
public import SpontaneousStochasticity.Brown.Clock
import SpontaneousStochasticity.Brown.Occupation
import SpontaneousStochasticity.Brown.ClockOccupation
import SpontaneousStochasticity.Brown.HeatPathLaw

/-!
# Brownian Dirichlet powers at independent clocks

Iterating the continuous representative agrees pointwise with iterating
the normalized potential of the killed heat semigroup. Its powers are
therefore the observations at the independent clock sum.
-/

public section

namespace SpontaneousStochasticity.Brown

open DivergenceFormProcess.Form Homogenization MarkovProcess MarkovProcess.SubMarkovKernelSemigroup
open MeasureTheory Viscous Set ZeroTraceSobolev
open scoped ENNReal NNReal BoundedContinuousFunction

variable {d : ℕ} [NeZero d]

/-- The normalized scalar Dirichlet resolvent on bounded continuous cube data. -/
@[expose] noncomputable def brownianCubeDiscountedResolvent
    (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (sigma rate : Set.Ioi (0 : ℝ)) (f : openCube z r →ᵇ ℝ) : openCube z r →ᵇ ℝ := by
  let Q := openCube z r
  let v := brownianDirichletRep hd z hr sigma rate.property.le (brownianCubeLoad z r f)
    (brownianCubeLoad_memLp_top z r f)
  let inc : C(Q, closure Q) :=
    ⟨fun x => ⟨x.1, subset_closure x.2⟩, continuous_subtype_val.subtype_mk _⟩
  letI : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp
    (Resolvent.killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
  exact rate.1 • (BoundedContinuousFunction.mkOfCompact v).compContinuous inc

/-- The normalized continuous representative acts on scalar classes by
the same operator as the quantitative comparison. -/
theorem brownianCubeLoad_discountedResolvent
    (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (sigma rate : Set.Ioi (0 : ℝ)) (f : openCube z r →ᵇ ℝ) :
    brownianCubeLoad z r (brownianCubeDiscountedResolvent hd z hr sigma rate f) =
      rate.1 • toL2 (brownianDirichlet z r sigma rate.property.le (brownianCubeLoad z r f)) := by
  let Q := openCube z r
  let A := brownianCubeDiscountedResolvent hd z hr sigma rate f
  let W := toL2 (brownianDirichlet z r sigma rate.property.le (brownianCubeLoad z r f))
  let v := brownianDirichletRep hd z hr sigma rate.property.le (brownianCubeLoad z r f)
    (brownianCubeLoad_memLp_top z r f)
  have hv := ((brownianDirichletRep_spec hd z hr sigma rate.property.le (brownianCubeLoad z r f)
    (brownianCubeLoad_memLp_top z r f) v).2 rfl).2
  have hQ := (Resolvent.killed_openCube_domain z r).isOpen
  apply Lp.ext
  filter_upwards [(brownianCubeData_memLp_two z r A).coeFn_toLp, Lp.coeFn_smul rate.1 W,
    hv, ae_restrict_mem (μ := (volume : Measure (Vec d))) hQ.measurableSet] with y ha hw hy hmem
  calc
    brownianCubeLoad z r A y = extendCubeDatum Q A y := ha
    _ = A ⟨y, hmem⟩ := domainExtension_of_mem hmem
    _ = rate.1 * v ⟨y, subset_closure hmem⟩ := rfl
    _ = rate.1 * W y := congrArg (rate.1 * ·) (hy (subset_closure hmem)).symm
    _ = (rate.1 • W) y := hw.symm

private theorem brownianCubeDiscountedResolvent_apply
    (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (sigma rate : Set.Ioi (0 : ℝ)) (f : openCube z r →ᵇ ℝ) (x : openCube z r) :
    brownianCubeDiscountedResolvent hd z hr sigma rate f x =
      rate.1 * ∫ p, cubeOccupation (openCube z r) rate.1 f p
        ∂(brownianPathLaw sigma x.1).toMeasure := by
  change rate.1 * brownianDirichletRep hd z hr sigma rate.property.le (brownianCubeLoad z r f)
    (brownianCubeLoad_memLp_top z r f) ⟨x.1, subset_closure x.2⟩ = _
  rw [brownianDirichlet_eq_brownian_occupation]

/-- Powers of the normalized scalar PDE resolvent equal the killed Brownian
observations at the sum of independent rate-`λ` clocks, for all interior starts. -/
theorem brownianCubeDiscountedResolvent_iterate_exponentialClockSum
    (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (sigma rate : Set.Ioi (0 : ℝ)) (k : ℕ) (f : openCube z r →ᵇ ℝ) (x : openCube z r) :
    (brownianCubeDiscountedResolvent hd z hr sigma rate)^[k] f x =
      ∫ p : NNReal × ContinuousPath (Vec d),
        {p : NNReal × ContinuousPath (Vec d) |
          (p.1 : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) p.2}.indicator
          (fun p => extendCubeDatum (openCube z r) f (p.2 p.1)) p
          ∂(exponentialClockSum rate k).prod (brownianPathLaw sigma x.1).toMeasure := by
  let Q := openCube z r
  let hQ := (Resolvent.killed_openCube_domain z r).isOpen
  let P := brownianHeatSemigroup d sigma
  let hP : P.IsConservative := brownianHeatSemigroup_isConservative sigma
  let hF : P.IsFellerKernelSemigroup := brownianHeat_isFeller sigma
  let hK : P.KolmogorovRegular hP := brownianHeat_kolmogorovRegular sigma
  let K := IsConservative.killedSemigroup P hP Q hQ hF hK
  let A := brownianCubeDiscountedResolvent hd z hr sigma rate
  let B (g : Q → ℝ) (y : Q) := rate.1 * ∫ q, g q ∂K.resolventPotential rate.1 y
  have hExt (g : Q →ᵇ ℝ) : (fun y : Q => extendCubeDatum Q g y.1) = (g : Q → ℝ) := by
    funext y
    exact domainExtension_of_mem y.2
  have hClock (g : Q →ᵇ ℝ) (n : ℕ) (y : Q) :=
    killed_resolvent_iterate_exponentialClockSum hP hF hK Q hQ rate n y
      (measurable_extendCubeDatum z r g) ⟨‖g‖, abs_extendCubeDatum_le_norm z r g⟩
  have hc :
      Function.Semiconj (fun g : Q →ᵇ ℝ => (g : Q → ℝ)) A B := by
    intro w
    funext y
    have hOne := hClock w 1 y
    change B^[1] (fun y : Q => extendCubeDatum Q w y.1) y = _ at hOne
    rw [hExt, Function.iterate_one, exponentialClockSum_one,
      ← brownianPathLaw_eq_continuousProcess] at hOne
    rw [integral_exponentialClock_occupation Q hQ rate _ (measurable_extendCubeDatum z r w)
      (abs_extendCubeDatum_le_norm z r w)] at hOne
    exact (brownianCubeDiscountedResolvent_apply hd z hr sigma rate w y).trans hOne.symm
  have hAll := hClock f k x
  change B^[k] (fun y : Q => extendCubeDatum Q f y.1) x = _ at hAll
  rw [hExt, ← brownianPathLaw_eq_continuousProcess] at hAll
  exact (congrFun (hc.iterate_right k f) x).trans hAll

end SpontaneousStochasticity.Brown
