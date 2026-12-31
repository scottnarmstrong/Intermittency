module

public import SpontaneousStochasticity.Brown.Contraction
public import SpontaneousStochasticity.Viscous.Exist.Representative
public import SpontaneousStochasticity.Viscous.Assembly.Law
public import SpontaneousStochasticity.Brown.CubeData
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # Continuous viscous resolvent factors and their square-integrable classes -/

public section

namespace SpontaneousStochasticity.Gauss

open Brown DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent Set Viscous
open ZeroTraceSobolev
open scoped BoundedContinuousFunction

variable {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
  (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
  (nu : Set.Ioi (0 : ℝ)) (z : Vec d) {r : ℝ} (hr : 0 < r) (rate : Set.Ioi (0 : ℝ))

/-- The normalized viscous Dirichlet resolvent acting on bounded continuous cube data. -/
@[expose] noncomputable def gaussianViscousCubeDiscountedResolvent
    (f : openCube z r →ᵇ ℝ) : openCube z r →ᵇ ℝ := by
  let Q := openCube z r
  let v := viscousCubeRep hg j nu hd z hr rate.1 rate.property.le (extendCubeDatum Q f)
    (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)
  letI : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp
    (killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
  let inc : C(Q, closure Q) :=
    ⟨fun x => ⟨x.1, subset_closure x.2⟩, continuous_subtype_val.subtype_mk _⟩
  exact rate.1 • (BoundedContinuousFunction.mkOfCompact (v.comp ⟨Subtype.val,
    continuous_subtype_val⟩)).compContinuous inc

/-- The continuous viscous step evaluates to the expected killed observation
at a single exponential time, in discounted-occupation form. -/
theorem gaussianViscousCubeDiscountedResolvent_apply (f : openCube z r →ᵇ ℝ)
    (x : openCube z r) :
    gaussianViscousCubeDiscountedResolvent hd hg j nu z hr rate f x =
      rate.1 * ∫ p, cubeOccupation (openCube z r) rate.1 f p
        ∂(livePathLawFor hd hg j nu x.1).toMeasure := by
  change rate.1 * viscousCubeRep hg j nu hd z hr rate.1 rate.property.le
    (extendCubeDatum (openCube z r) f) (measurable_extendCubeDatum z r f)
    (abs_extendCubeDatum_le_norm z r f) x.1 = _
  rw [viscousCubeRep_eq_integral_of_isViscousPathFamily hd
    (livePathLawFor_isViscousPathFamily hd hg j nu) z hr _ _ f x.2]

/-- Passing to the scalar class intertwines the continuous viscous factor
and the factor used in the operator-norm comparison. -/
theorem gaussian_viscousCubeLoad_discountedResolvent (f : openCube z r →ᵇ ℝ) :
    brownianCubeLoad z r (gaussianViscousCubeDiscountedResolvent hd hg j nu z hr rate f) =
      rate.1 • brownianViscousResolvent hg j z r nu rate.property.le (brownianCubeLoad z r f) := by
  let Q := openCube z r
  let g := gaussianViscousCubeDiscountedResolvent hd hg j nu z hr rate f
  let v := viscousCubeRep hg j nu hd z hr rate.1 rate.property.le
    (extendCubeDatum Q f) (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)
  let L := brownianCubeLoad z r f
  obtain ⟨_, u, huv, hu⟩ := viscousCubeRep_spec hg j nu hd z hr rate.1 rate.property.le
    (extendCubeDatum Q f) (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)
  have hc : ofH10Function u = killedResolvent hg j z r nu.property rate.property.le L := by
    apply killedResolvent_eq_of_weak_lift
    apply hu.congr_datum
    filter_upwards [(brownianCubeData_memLp_two z r f).coeFn_toLp] with y hy
    exact congrArg (· - rate.1 * u.toH1Function.toFun y) hy
  have hC := (killed_openCube_domain z r).isOpen.measurableSet
  rw [brownianViscousResolvent_apply, ← hc, toL2_ofH10Function]
  apply Lp.ext
  filter_upwards [(brownianCubeData_memLp_two z r g).coeFn_toLp,
    Lp.coeFn_smul rate.1 u.toH1Function.toScalarL2, u.toH1Function.coeFn_toScalarL2,
    huv, ae_restrict_mem (μ := volume) hC] with y hdata hsm hU hv hy
  calc
    brownianCubeLoad z r g y = extendCubeDatum Q g y := hdata
    _ = g ⟨y, hy⟩ := domainExtension_of_mem hy
    _ = rate.1 * v y := rfl
    _ = rate.1 * u.toH1Function.toFun y := congrArg (rate.1 * ·) hv.symm
    _ = rate.1 * u.toH1Function.toScalarL2 y := congrArg (rate.1 * ·) hU.symm
    _ = _ := hsm.symm

end SpontaneousStochasticity.Gauss
