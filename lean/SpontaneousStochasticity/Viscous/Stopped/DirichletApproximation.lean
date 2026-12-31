module

public import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary
public import SpontaneousStochasticity.Viscous.Stopped.ResolventDynkin
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PartWholeHarmonic
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueHarmonicDensity
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Regularity.ScalarWeakMaximumPrinciple

/-!
# Approximation by resolvent boundary values

A whole-space generator-domain lift satisfies Dynkin's formula. Subtracting
the cube Green potential of its residual minus the desired source gives the
same identity with the desired source. The weak maximum principle controls
the difference from the prescribed variational solution by the error in the
lift.
-/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Homogenization MarkovProcess MarkovProcess.Semigroup
open MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction ZeroAtInfty

noncomputable section

variable {d : ℕ} [NeZero d] {gamma : ℝ} {hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32}
  {j : OmegaReg d gamma} {nu : {v : ℝ // 0 < v}} {L : Vec d → PathLaw d}

private theorem stopped_resolvent_lift_weak (hd : 2 ≤ d) (z : Vec d) (r : ℝ)
    (μ : PositiveShift) (g : C₀(Vec d, ℝ)) :
    let A := viscousAnalyticData hgamma j nu hd
    let R := (viscousC0BarrierData hgamma j nu hd).resolvent
    let Z := R.toContractiveResolvent.operator μ g
    ∃ p : H1Function (openCube z r), p.toFun = Z ∧
      IsScalarForcedWeakSolution A.a (openCube z r) (g - (μ : ℝ) • Z) p := by
  let A := viscousAnalyticData hgamma j nu hd
  let hQ := viscousCube_domain z r
  let hD := abs_apply_le_norm_zeroAtInfty g
  obtain ⟨p, hp, hw⟩ := A.exists_h1Function_analyticMinimalResolventReal_part hQ μ
    g.continuous.measurable (norm_nonneg g) hD
  exact ⟨p, hp, hw⟩

private theorem stopped_lift_ae_error (hd : 2 ≤ d) (z : Vec d) (r : ℝ)
    {u p Z : H1Function (openCube z r)} {W : H10Function (openCube z r)}
    {F : Vec d → ℝ} (hu : IsScalarForcedWeakSolution (viscousAnalyticData hgamma j nu hd).a
      (openCube z r) F u)
    (hZW : IsScalarForcedWeakSolution (viscousAnalyticData hgamma j nu hd).a
      (openCube z r) F (Z - W.toH1Function))
    (hup : MemH10 (openCube z r) (fun y => u.toFun y - p.toFun y))
    {ε : ℝ} (hε : ∀ y, |p.toFun y - Z.toFun y| ≤ ε) :
    ∀ᵐ y ∂volume.restrict (openCube z r),
      |u.toFun y - (Z.toFun y - W.toH1Function.toFun y)| ≤ ε := by
  let Q := openCube z r
  let hQ := viscousCube_domain z r
  let A := viscousAnalyticData hgamma j nu hd
  let Y := u - (Z - W.toH1Function)
  let q := p - Z
  have hEll := partEllipticity A hQ
  have hY : IsScalarForcedWeakSolution A.a Q (fun _ => 0) Y := by
    refine (hu.sub hEll hZW).congr_datum ?_
    exact Filter.Eventually.of_forall fun y => (sub_self (F y)).symm
  have htrace : MemH10 Q (fun y => Y.toFun y - q.toFun y) := by
    have heq : (fun y => Y.toFun y - q.toFun y) =
        (fun y => (u.toFun y - p.toFun y) + W.toH1Function.toFun y) := by
      funext y
      simp only [Y, q, H1Function.sub_toFun]
      ring
    rw [heq]
    exact memH10_add hup W.memH10
  have habs := ae_abs_le_of_isScalarForcedWeakSolution_zero hQ A.hnu hEll hY htrace (fun y => by
    change |(p - Z).toFun y| ≤ ε
    rw [H1Function.sub_toFun]
    exact hε y)
  filter_upwards [habs] with y hy
  simpa only [Y, H1Function.sub_toFun] using hy

private theorem stopped_lift_dynkin_sub (hd : 2 ≤ d)
    (hL : IsViscousPathFamily hgamma j nu L) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (μ : PositiveShift) (g : C₀(Vec d, ℝ)) (f : openCube z r →ᵇ ℝ) :
    let Q := openCube z r
    let R := (viscousC0BarrierData hgamma j nu hd).resolvent
    let Z := R.toContractiveResolvent.operator μ g
    let G : Q →ᵇ ℝ := (g - (μ : ℝ) • Z).toBCF.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
    let W := viscousCubeRep hgamma j nu hd z hr 0 le_rfl (extendCubeDatum Q (G - f))
      (measurable_extendCubeDatum z r (G - f)) (abs_extendCubeDatum_le_norm z r (G - f))
    ∀ (t : NNReal) (x : Vec d), x ∈ Q →
      (∫ w, Z (w (ContinuousPath.exitTimeTrunc Q t w)) -
        W (w (ContinuousPath.exitTimeTrunc Q t w)) ∂(L x).toMeasure) =
        Z x - W x - ∫ w, cubeStoppedIntegral Q t f w ∂(L x).toMeasure := by
  dsimp only
  intro t x hx
  let Q := openCube z r
  let R := (viscousC0BarrierData hgamma j nu hd).resolvent
  let Z := R.toContractiveResolvent.operator μ g
  let G : Q →ᵇ ℝ := (g - (μ : ℝ) • Z).toBCF.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
  let W := viscousCubeRep hgamma j nu hd z hr 0 le_rfl (extendCubeDatum Q (G - f))
    (measurable_extendCubeDatum z r (G - f)) (abs_extendCubeDatum_le_norm z r (G - f))
  let hQ := viscousCube_domain z r
  have hc : IsCompact (closure Q) := hQ.isBoundedDomain.isBounded.isCompact_closure
  obtain ⟨_, hM⟩ := hL.1
  change (∫ w, Z (w (ContinuousPath.exitTimeTrunc Q t w)) -
      W (w (ContinuousPath.exitTimeTrunc Q t w)) ∂(L x).toMeasure) = _
  have hZi : Integrable (fun w => Z (w (ContinuousPath.exitTimeTrunc Q t w))) (L x).toMeasure :=
    integrable_viscous_stopped_eval hM hQ.isOpen hc t hx Z.continuous
  have hWi : Integrable (fun w => W (w (ContinuousPath.exitTimeTrunc Q t w))) (L x).toMeasure :=
    integrable_viscous_stopped_eval hM hQ.isOpen hc t hx W.continuous
  rw [integral_sub hZi hWi]
  have hZ := viscous_stopped_resolvent_dynkin hd hL z r μ g t x
  have hW := viscousCubeRep_stopped hd hL z hr (G - f) t x hx
  dsimp only at hZ hW
  rw [hZ, hW]
  let I (F : Q →ᵇ ℝ) := ∫ w, cubeStoppedIntegral Q t F w ∂(L x).toMeasure
  have hI : I (G - f) = I G - I f := by
    change (∫ w, cubeStoppedIntegral Q t (G - f) w ∂(L x).toMeasure) = _
    calc
      _ = ∫ w, (cubeStoppedIntegral Q t G w - cubeStoppedIntegral Q t f w) ∂(L x).toMeasure :=
        integral_congr_ae (Filter.Eventually.of_forall (cubeStoppedIntegral_sub z r t G f))
      _ = _ := integral_sub (integrable_viscous_cubeStoppedIntegral z r t G (L x).toMeasure)
        (integrable_viscous_cubeStoppedIntegral z r t f (L x).toMeasure)
  change Z x - I G - (W x - I (G - f)) = Z x - W x - I f
  rw [hI]
  ring

/-- Resolvent lifts approximate the boundary and the weak solution, while
already satisfying the stopped identity with the specified source. -/
theorem exists_viscous_stopped_dirichlet_approximation (hd : 2 ≤ d)
    (hL : IsViscousPathFamily hgamma j nu L) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (f : openCube z r →ᵇ ℝ) (u p : H1Function (openCube z r))
    (φ : C₀(Vec d, ℝ)) (hp : p.toFun = φ)
    (hu0 : MemH10 (openCube z r) (fun y => u.toFun y - p.toFun y))
    (hu : IsScalarForcedWeakSolution (viscousAnalyticData hgamma j nu hd).a
      (openCube z r) (extendCubeDatum (openCube z r) f) u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : C(Vec d, ℝ),
      (∀ y ∉ openCube z r, |v y - φ y| ≤ ε) ∧
      (∀ᵐ y ∂volume.restrict (openCube z r), |u.toFun y - v y| ≤ ε) ∧
      ∀ (t : NNReal) (x : Vec d), x ∈ openCube z r →
        (∫ w, v (w (ContinuousPath.exitTimeTrunc (openCube z r) t w))
          ∂(L x).toMeasure) =
          v x - ∫ w, cubeStoppedIntegral (openCube z r) t f w ∂(L x).toMeasure := by
  let Q := openCube z r
  let R := (viscousC0BarrierData hgamma j nu hd).resolvent
  let μ : PositiveShift := ⟨1, one_pos⟩
  obtain ⟨_, ⟨g, rfl⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp (R.toContractiveResolvent.denseRange μ φ) ε hε
  let Z := R.toContractiveResolvent.operator μ g
  let G : Q →ᵇ ℝ := (g - (μ : ℝ) • Z).toBCF.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
  have hZφ (y : Vec d) : |Z y - φ y| ≤ ε := by
    calc
      _ ≤ ‖Z - φ‖ := abs_apply_le_norm_zeroAtInfty (Z - φ) y
      _ = dist φ Z := by rw [dist_comm, dist_eq_norm]
      _ ≤ ε := hdist.le
  let W := viscousCubeRep hgamma j nu hd z hr 0 le_rfl (extendCubeDatum Q (G - f))
    (measurable_extendCubeDatum z r (G - f)) (abs_extendCubeDatum_le_norm z r (G - f))
  obtain ⟨hW0, w, hwW, hw⟩ := viscousCubeRep_spec hgamma j nu hd z hr 0 le_rfl
    (extendCubeDatum Q (G - f)) (measurable_extendCubeDatum z r (G - f))
    (abs_extendCubeDatum_le_norm z r (G - f))
  simp only [zero_mul, sub_zero] at hw
  obtain ⟨q, hq, hqweak⟩ := stopped_resolvent_lift_weak (hgamma := hgamma)
    (j := j) (nu := nu) hd z r μ g
  have hQ := viscousCube_domain z r
  have hEll := partEllipticity (viscousAnalyticData hgamma j nu hd) hQ
  have hsol := (hqweak.sub hEll hw).congr_datum (g' := extendCubeDatum Q f) (by
    filter_upwards [ae_restrict_mem (μ := volume) hQ.isOpen.measurableSet] with y hy
    rw [extendCubeDatum_apply Q f, extendCubeDatum_apply Q (G - f),
      dite_eq_left hy, dite_eq_left hy, BoundedContinuousFunction.sub_apply]
    change f ⟨y, hy⟩ = G ⟨y, hy⟩ - (G ⟨y, hy⟩ - f ⟨y, hy⟩)
    ring)
  have he := stopped_lift_ae_error hd z r hu hsol hu0 (fun y => by
    rw [hp, hq, abs_sub_comm]
    exact hZφ y)
  let v : C(Vec d, ℝ) := Z.toContinuousMap - W
  refine ⟨v, fun y hy => ?_, ?_, stopped_lift_dynkin_sub hd hL z hr μ g f⟩
  · change |Z y - W y - φ y| ≤ ε
    rw [hW0 y hy, sub_zero]
    exact hZφ y
  · filter_upwards [he, hwW] with y hy hwy
    change |u.toFun y - (Z y - W y)| ≤ ε
    simpa only [hq, hwy] using hy

end

end SpontaneousStochasticity.Viscous
