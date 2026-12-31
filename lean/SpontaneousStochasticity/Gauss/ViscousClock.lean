module

public import SpontaneousStochasticity.Gauss.ViscousResolvent
public import SpontaneousStochasticity.Brown.ClockPath
import SpontaneousStochasticity.Brown.ClockOccupation
import SpontaneousStochasticity.Viscous.Exist.Transport
import SpontaneousStochasticity.Viscous.Exist.Euclidean
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.Viscous.Kernel.Identification
import SpontaneousStochasticity.Viscous.Live.Process
import SpontaneousStochasticity.Viscous.Markov.Descent

/-! # The law of the killed viscous path at the independent clock sum -/

public section

namespace SpontaneousStochasticity.Gauss

open Brown DivergenceFormProcess.Form DivergenceFormProcess.LiveRestriction
open Homogenization MarkovProcess MarkovProcess.SubMarkovKernelSemigroup MeasureTheory Set Viscous
open scoped BoundedContinuousFunction ENNReal NNReal

variable {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
  (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
  (nu : Set.Ioi (0 : ℝ)) (z : Vec d) {r : ℝ} (hr : 0 < r) (rate : Set.Ioi (0 : ℝ))

private theorem gaussian_viscous_clock_compact_integral (k : ℕ)
    (f : openCube z r →ᵇ ℝ) (x : openCube z r) :
    let Q := openCube z r
    let V := ((↑) : Vec d → OnePoint (Vec d)) '' Q
    let F := onePointRealExtension (extendCubeDatum Q f)
    let hreg := viscousOnePointRegular hg j nu hd
    letI := hreg.metricSpace
    letI := hreg.completeSpace
    (∫ p : ℝ≥0 × ContinuousPath (OnePoint (Vec d)),
      {p : ℝ≥0 × ContinuousPath (OnePoint (Vec d)) |
        (p.1 : ℝ≥0∞) < ContinuousPath.exitTime V p.2}.indicator (fun p => F (p.2 p.1)) p
      ∂(exponentialClockSum rate k).prod (onePointProcess hreg (x.1 : OnePoint (Vec d)))) =
      ∫ p : ℝ≥0 × ContinuousPath (Vec d),
        {p : ℝ≥0 × ContinuousPath (Vec d) |
          (p.1 : ℝ≥0∞) < ContinuousPath.exitTime Q p.2}.indicator
            (fun p => extendCubeDatum Q f (p.2 p.1)) p
          ∂(exponentialClockSum rate k).prod (livePathLawFor hd hg j nu x.1).toMeasure := by
  intro Q V F hreg
  let := hreg.metricSpace
  let := hreg.completeSpace
  let mu := (livePathLawFor hd hg j nu x.1).toMeasure
  let rho := exponentialClockSum rate k
  let := exponentialClockSum_isProbabilityMeasure rate k
  have he := (livePath_measurableEmbedding (d := d)).measurable
  have hLaw : livePathLawFor hd hg j nu = livePathLaw hreg :=
    isViscousPathFamily_unique hd (livePathLawFor_isViscousPathFamily hd hg j nu)
      (livePathLaw_isViscousPathFamily hg j nu hd)
  have hmap : mu.map livePath = onePointProcess hreg (x.1 : OnePoint (Vec d)) := by
    change ((livePathLawFor hd hg j nu x.1).toMeasure).map livePath = _
    rw [hLaw]
    exact livePathLaw_map_livePath hreg (viscous_kernel_identification hg j nu hd).1 x.1
  have hprod : (rho.prod mu).map (Prod.map id livePath) =
      rho.prod (onePointProcess hreg (x.1 : OnePoint (Vec d))) := by
    rw [← Measure.map_prod_map rho mu measurable_id he, Measure.map_id, hmap]
  have hV : IsOpen V := OnePoint.isOpen_image_coe.mpr (viscousCube_domain z r).isOpen
  have hSV : MeasurableSet {p : ℝ≥0 × ContinuousPath (OnePoint (Vec d)) |
      (p.1 : ℝ≥0∞) < ContinuousPath.exitTime V p.2} := measurableSet_lt
    (measurable_coe_nnreal_ennreal.comp measurable_fst)
    ((ContinuousPath.measurable_exitTime V hV).comp measurable_snd)
  have hEval : Measurable (fun p : ℝ≥0 × ContinuousPath (OnePoint (Vec d)) => p.2 p.1) :=
    (ContinuousEval.continuous_eval.comp continuous_swap).measurable
  have hF : Measurable F := measurable_onePointRealExtension (measurable_extendCubeDatum z r f)
  let G := {p : ℝ≥0 × ContinuousPath (OnePoint (Vec d)) |
    (p.1 : ℝ≥0∞) < ContinuousPath.exitTime V p.2}.indicator (fun p => F (p.2 p.1))
  change (∫ p, G p ∂rho.prod (onePointProcess hreg (x.1 : OnePoint (Vec d)))) = _
  rw [← hprod]
  have hG : Measurable G := (hF.comp hEval).indicator hSV
  refine (integral_map (measurable_id.prodMap he).aemeasurable hG.aestronglyMeasurable).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
  have ht : ContinuousPath.exitTime V (livePath p.2) = ContinuousPath.exitTime Q p.2 :=
    exitTime_image_pathPostcomp (liveEmbedding (Vec d)) injective_liveCoe Q p.2
  let S := {q : ℝ≥0 × ContinuousPath (OnePoint (Vec d)) |
    (q.1 : ℝ≥0∞) < ContinuousPath.exitTime V q.2}
  let U := {q : ℝ≥0 × ContinuousPath (Vec d) |
    (q.1 : ℝ≥0∞) < ContinuousPath.exitTime Q q.2}
  change S.indicator (fun q => F (q.2 q.1)) (p.1, livePath p.2) =
    U.indicator (fun q => extendCubeDatum Q f (q.2 q.1)) p
  have hmem : (p.1, livePath p.2) ∈ S ↔ p ∈ U := by
    change ((p.1 : ℝ≥0∞) < ContinuousPath.exitTime V (livePath p.2)) ↔
      (p.1 : ℝ≥0∞) < ContinuousPath.exitTime Q p.2
    rw [ht]
  by_cases hp : p ∈ U
  · rw [indicator_of_mem (hmem.2 hp), indicator_of_mem hp]
    change F (livePath p.2 p.1) = extendCubeDatum Q f (p.2 p.1)
    rw [livePath_apply]
    exact onePointRealExtension_coe _ _
  · rw [indicator_of_notMem (hmem.not.2 hp), indicator_of_notMem hp]

/-- Viscous counterpart of the killed Brownian clock identity. It holds for
every bounded continuous datum and every start in the cube. -/
theorem gaussian_viscousCubeDiscountedResolvent_iterate_exponentialClockSum
    (k : ℕ) (f : openCube z r →ᵇ ℝ) (x : openCube z r) :
    (gaussianViscousCubeDiscountedResolvent hd hg j nu z hr rate)^[k] f x =
      ∫ p : ℝ≥0 × ContinuousPath (Vec d),
        {p : ℝ≥0 × ContinuousPath (Vec d) |
          (p.1 : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) p.2}.indicator
          (fun p => extendCubeDatum (openCube z r) f (p.2 p.1)) p
          ∂(exponentialClockSum rate k).prod (livePathLawFor hd hg j nu x.1).toMeasure := by
  let Q := openCube z r
  let V := ((↑) : Vec d → OnePoint (Vec d)) '' Q
  let hreg := viscousOnePointRegular hg j nu hd
  let := hreg.metricSpace
  let := hreg.completeSpace
  let R := (viscousC0BarrierData hg j nu hd).resolvent
  let P := R.onePointKernelSemigroup
  let hP : P.IsConservative := R.isConservative_onePointKernelSemigroup
  let hF : P.IsFellerKernelSemigroup := R.isFellerKernelSemigroup_onePointKernelSemigroup
  let hK : P.KolmogorovRegular hP := hreg.kolmogorovRegular
  have hQ : IsOpen Q := (viscousCube_domain z r).isOpen
  have hV : IsOpen V := OnePoint.isOpen_image_coe.mpr hQ
  let K := IsConservative.killedSemigroup P hP V hV hF hK
  let A := gaussianViscousCubeDiscountedResolvent hd hg j nu z hr rate
  let B (g : V → ℝ) (y : V) := rate.1 * ∫ q, g q ∂K.resolventPotential rate.1 y
  let F (g : Q →ᵇ ℝ) := onePointRealExtension (extendCubeDatum Q g)
  let inc (y : Q) : V := ⟨(y.1 : OnePoint (Vec d)), y.1, y.2, rfl⟩
  have hExt (g : Q →ᵇ ℝ) (y : Q) : F g (inc y).1 = g y := by
    rw [show (inc y).1 = (y.1 : OnePoint (Vec d)) by rfl]
    exact (onePointRealExtension_coe _ _).trans (domainExtension_of_mem y.2)
  have hClock (g : Q →ᵇ ℝ) (n : ℕ) (y : Q) :
      B^[n] (fun v : V => F g v.1) (inc y) =
        ∫ p : ℝ≥0 × ContinuousPath (Vec d),
          {p : ℝ≥0 × ContinuousPath (Vec d) |
            (p.1 : ℝ≥0∞) < ContinuousPath.exitTime Q p.2}.indicator
            (fun p => extendCubeDatum Q g (p.2 p.1)) p
          ∂(exponentialClockSum rate n).prod (livePathLawFor hd hg j nu y.1).toMeasure := by
    refine (killed_resolvent_iterate_exponentialClockSum hP hF hK V hV rate n (inc y)
      (measurable_onePointRealExtension (measurable_extendCubeDatum z r g)) ⟨‖g‖, ?_⟩).trans
      (gaussian_viscous_clock_compact_integral hd hg j nu z rate n g y)
    intro w
    rw [Real.norm_eq_abs]
    exact abs_onePointRealExtension_le (norm_nonneg g) (abs_extendCubeDatum_le_norm z r g) w
  have hc : Function.Semiconj (fun g : Q →ᵇ ℝ => fun y : V => F g y.1) A B := by
    intro g
    funext y
    obtain ⟨u, hu, he⟩ := y.2
    let u' : Q := ⟨u, hu⟩
    have hy : y = inc u' := Subtype.ext he.symm
    rw [hy]
    change F (A g) (inc u').1 = B (fun v => F g v.1) (inc u')
    rw [hExt]
    have hOne := hClock g 1 u'
    rw [Function.iterate_one, exponentialClockSum_one,
      integral_exponentialClock_occupation Q hQ rate _ (measurable_extendCubeDatum z r g)
        (abs_extendCubeDatum_le_norm z r g)] at hOne
    exact (gaussianViscousCubeDiscountedResolvent_apply hd hg j nu z hr rate g u').trans hOne.symm
  have hAll := hClock f k x
  have he := congrFun (hc.iterate_right k f) (inc x)
  change F (A^[k] f) (inc x).1 = B^[k] (fun y : V => F f y.1) (inc x) at he
  rw [hExt] at he
  exact he.trans hAll

end SpontaneousStochasticity.Gauss
