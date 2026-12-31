module

public import SpontaneousStochasticity.Viscous.Assembly.CubeRepresentative
import SpontaneousStochasticity.Viscous.Assembly.CubeSolution
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitTimePDEIdentification
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PartGreenLimit
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PartDomainTransport

/-! # Measurability of the scalar cube resolvent in sample, viscosity and load -/

public section

namespace SpontaneousStochasticity.Viscous

open Algsuperdiff.Section5.Support DivergenceFormProcess.Form Homogenization
open MeasureTheory Set ZeroTraceSobolev
open scoped Matrix.Norms.Elementwise Topology

noncomputable section

variable {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
  (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)

private def sampleCubeCoefficient (Q : Set (Vec d))
    (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) : ViscousCubeCoefficient Q :=
  ⟨(nu, ContinuousMap.const (closure Q) (nu.1 • (1 : Mat d)) +
    anchoredStreamRestrict hgamma (closure Q) j), fun x => by
      change symmPart (nu.1 • (1 : Mat d) + anchoredStream hgamma j x) = _
      exact (viscousAnalyticData hgamma j nu hd).hsymm x⟩

private theorem sampleCubeCoefficient_on (Q : Set (Vec d))
    (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) {x : Vec d} (hx : x ∈ Q) :
    viscousCubeCoefficientField (sampleCubeCoefficient hd hgamma Q j nu) x =
      (viscousAnalyticData hgamma j nu hd).a x := by
  rw [viscousCubeCoefficientField_apply _ (subset_closure hx)]
  rfl

variable {S : Type*} [MeasurableSpace S]

private theorem measurable_sampleCubeCoefficient (Q : Set (Vec d))
    (hQ : IsCompact (closure Q)) [CompactSpace (closure Q)]
    {j : S → OmegaReg d gamma} {nu : S → {v : ℝ // 0 < v}}
    (hj : Measurable j) (hnu : Measurable nu) :
    Measurable (fun s => sampleCubeCoefficient hd hgamma Q (j s) (nu s)) := by
  have hc : Continuous (fun v : ℝ =>
      ContinuousMap.const (closure Q) (v • (1 : Mat d))) :=
    (ContinuousMap.continuous_const' (X := closure Q)).comp (continuous_id.smul continuous_const)
  exact (hnu.prodMk ((hc.measurable.comp (measurable_subtype_coe.comp hnu)).add
    ((measurable_anchoredStreamRestrict hgamma (closure Q) hQ).comp hj))).subtype_mk

private theorem viscousCubeSolution_eq_repToL2
    (z : Vec d) {r : ℝ} (hr : 0 < r) [CompactSpace (closure (openCube z r))]
    {lam : ℝ} (hlam : 0 ≤ lam) (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})
    (G : Vec d → ℝ) (hG : Measurable G) {D : ℝ} (hGD : ∀ x, |G x| ≤ D)
    (F : ScalarL2 (openCube z r)) (hF : F =ᵐ[volumeMeasureOn (openCube z r)] G) :
    let Q := openCube z r
    let V := viscousCubeRep hgamma j nu hd z hr lam hlam G hG hGD
    viscousCubeRepToL2 (viscousCube_domain z r) (V.restrict (closure Q)) =
      toL2 (viscousCubeSolution (viscousCube_domain z r) hlam
        (sampleCubeCoefficient hd hgamma Q j nu) F) := by
  dsimp only
  let Q := openCube z r
  let hQ := viscousCube_domain z r
  let V := viscousCubeRep hgamma j nu hd z hr lam hlam G hG hGD
  let p := sampleCubeCoefficient hd hgamma Q j nu
  obtain ⟨_, u, hu, hw⟩ := viscousCubeRep_spec hgamma j nu hd z hr lam hlam G hG hGD
  have hg : IsAlphaShiftedWeakSolution (viscousAnalyticData hgamma j nu hd).a Q lam F
      (ofH10Function u) := by
    refine isAlphaShiftedWeakSolution_of_isScalarForcedWeakSolution hQ u hw F ?_
    filter_upwards [hF] with x hx
    rw [sub_add_cancel]
    exact hx
  have hweak : IsAlphaShiftedWeakSolution (viscousCubeCoefficientField p) Q lam F
      (ofH10Function u) := by
    intro w
    have hc : coefficientPairing (viscousCubeCoefficientField p) Q
        (gradient (ofH10Function u)) (gradient w) =
        coefficientPairing (viscousAnalyticData hgamma j nu hd).a Q
          (gradient (ofH10Function u)) (gradient w) := by
      rw [coefficientPairing_eq_integral_inner, coefficientPairing_eq_integral_inner]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) hQ.isOpen.measurableSet] with x hx
      rw [sampleCubeCoefficient_on hd hgamma Q j nu hx]
    rw [hc]
    exact hg w
  rw [← viscousCubeSolution_weak_unique hQ hlam p hweak, toL2_ofH10Function]
  apply Lp.ext
  filter_upwards [viscousCubeRepToL2_ae hQ (V.restrict (closure Q)),
    u.toH1Function.coeFn_toScalarL2, hu, ae_restrict_mem (μ := volume) hQ.isOpen.measurableSet]
    with x hV hx hux hxQ
  exact (hV hxQ).trans (hux.symm.trans hx.symm)

private theorem measurable_cubeSolutionValue {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) [CompactSpace (closure Q)] {lam : ℝ} (hlam : 0 ≤ lam) :
    letI : MeasurableSpace (ScalarL2 Q) := borel (ScalarL2 Q)
    Measurable (fun p : ViscousCubeCoefficient Q × ScalarL2 Q =>
      toL2 (viscousCubeSolution hQ hlam p.1 p.2)) := by
  let : MeasurableSpace (ScalarL2 Q) := borel (ScalarL2 Q)
  have : BorelSpace (ScalarL2 Q) := ⟨rfl⟩
  have : BorelSpace (ViscousCubeCoefficient Q) := inferInstanceAs (BorelSpace (Subtype _))
  have : SecondCountableTopology (ViscousCubeCoefficient Q) :=
    inferInstanceAs (SecondCountableTopology (Subtype _))
  have hsol : Continuous (fun p : ViscousCubeCoefficient Q × ScalarL2 Q =>
      viscousCubeSolution hQ hlam p.1 p.2) := continuous_viscousCubeSolution hQ hlam
  have hval : Continuous (fun u : ZeroTraceSobolev Q => toL2 u) := (toL2 (U := Q)).continuous
  exact (hval.comp hsol).measurable

/-- Measurable (L^2) loads give measurable (L^2) resolvent values, jointly
with the regular sample and the positive viscosity. -/
theorem measurable_viscousCubeRepToL2_of_load (z : Vec d) {r : ℝ} (hr : 0 < r)
    [CompactSpace (closure (openCube z r))] {lam : ℝ} (hlam : 0 ≤ lam)
    {j : S → OmegaReg d gamma} {nu : S → {v : ℝ // 0 < v}}
    (hj : Measurable j) (hnu : Measurable nu)
    (F : S → ScalarL2 (openCube z r))
    (hF : @Measurable _ _ inferInstance (borel (ScalarL2 (openCube z r))) F)
    (G : S → Vec d → ℝ) (hG : ∀ s, Measurable (G s)) (D : S → ℝ)
    (hGD : ∀ s x, |G s x| ≤ D s)
    (hFG : ∀ s, F s =ᵐ[volumeMeasureOn (openCube z r)] G s) :
    @Measurable _ _ inferInstance (borel (ScalarL2 (openCube z r)))
      (fun s => viscousCubeRepToL2 (viscousCube_domain z r)
        ((viscousCubeRep hgamma (j s) (nu s) hd z hr lam hlam (G s) (hG s) (hGD s)).restrict
          (closure (openCube z r)))) := by
  let Q := openCube z r
  let hQ := viscousCube_domain z r
  let : MeasurableSpace (ScalarL2 Q) := borel (ScalarL2 Q)
  have hs : Measurable (fun s => sampleCubeCoefficient hd hgamma Q (j s) (nu s)) := measurable_sampleCubeCoefficient hd hgamma Q
    (hQ.isBoundedDomain.isBounded.isCompact_closure) hj hnu
  have hm : Measurable (fun s => toL2 (viscousCubeSolution hQ hlam
      (sampleCubeCoefficient hd hgamma Q (j s) (nu s)) (F s))) := by
    exact (measurable_cubeSolutionValue hQ hlam).comp (hs.prodMk hF)
  convert hm using 1
  funext s
  exact viscousCubeSolution_eq_repToL2 hd hgamma z hr hlam (j s) (nu s)
    (G s) (hG s) (hGD s) (F s) (hFG s)

/-- For a fixed bounded measurable ambient datum, the representative is
jointly measurable in sample, viscosity and evaluation, also at zero shift. -/
theorem measurable_viscousCubeRep_joint (z : Vec d) {r : ℝ} (hr : 0 < r)
    {lam : ℝ} (hlam : 0 ≤ lam) (G : Vec d → ℝ) (hG : Measurable G)
    {D : ℝ} (hGD : ∀ x, |G x| ≤ D) :
    Measurable (fun p : (OmegaReg d gamma × {v : ℝ // 0 < v}) × Vec d =>
      viscousCubeRep hgamma p.1.1 p.1.2 hd z hr lam hlam G hG hGD p.2) := by
  let Q := openCube z r
  let hQ := viscousCube_domain z r
  let : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  let V (p : OmegaReg d gamma × {v : ℝ // 0 < v}) :=
    viscousCubeRep hgamma p.1 p.2 hd z hr lam hlam G hG hGD
  have hL2 := measurable_viscousCubeRepToL2_of_load hd hgamma z hr hlam
    measurable_fst measurable_snd (fun _ => partDatumL2 hQ hG hGD) measurable_const
    (fun _ => G) (fun _ => hG) (fun _ => D) (fun _ => hGD) (fun _ => partDatumL2_ae hQ hG hGD)
  have heval := measurable_viscousCubeRep_eval hQ (v := fun p => (V p).restrict (closure Q)) hL2
  convert heval using 1
  funext p
  unfold viscousCubeRepExtend
  by_cases hx : p.2 ∈ Q
  · rw [dite_eq_left hx]
    rfl
  · rw [dite_eq_right hx]
    exact (viscousCubeRep_spec hgamma p.1.1 p.1.2 hd z hr lam hlam G hG hGD).1 p.2 hx

end

end SpontaneousStochasticity.Viscous
