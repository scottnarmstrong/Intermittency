module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Interfaces.Scalar
import SpontaneousStochasticity.CurrentOperatorLimit.Assembly.RateEvents
import SpontaneousStochasticity.CurrentOperatorLimit.Event
import SpontaneousStochasticity.CurrentOperatorLimit.PathClauses
import SpontaneousStochasticity.CurrentOperatorLimit.PathEvent
import SpontaneousStochasticity.Energyform.Cutoff
import SpontaneousStochasticity.Energyform.Resolvent
import SpontaneousStochasticity.Energyform.TestExtension
import SpontaneousStochasticity.Event.CenteredExit
import SpontaneousStochasticity.Invariance.InviscidL2
import SpontaneousStochasticity.Occupation.Identification
import SpontaneousStochasticity.Scalar.Scalar

/-! # The common event for currents and the path clauses on it -/

public section

namespace SpontaneousStochasticity.CurrentOperatorLimit

open Filter Homogenization MeasureTheory MarkovProcess Resolvent
open Algsuperdiff.Frozen.Assumptions
open Interfaces.Closed Interfaces.Event Interfaces.Gridselect Interfaces.Lpselect
open Interfaces.Oplimit Interfaces.Scalar Interfaces.Smoothrate
open scoped ENNReal NNReal Topology

/-- The event at `sections/10-currents.tex:209` uses the selection witness of
`sections/02-ideas.tex:180–189`, the killed occupation identity at lines 201–208,
and both dissipation clauses at lines 354–365. The latter hold on the same
selection event, which carries an inviscid family for both signs.
On any supplied inviscid locus, the identified laws agree at every start on the
full overlap, and the supplied law is jointly measurable on its entire locus. -/
theorem currents_common_event_cond
    (h_rate : Interfaces.Bilinear.rateIIStmt) (h_selection : selectionPropStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ kappa : ℝ, Interfaces.Common.isResolventRateExponent d cstar kappa ∧
      ∃ (gamma0 : ℝ), 0 < gamma0 ∧ ∃ hcap : gamma0 ≤ 1 / 32,
        ∃ (a delta Creg C₀ ep : ℝ), 0 < a ∧
        ∀ (gamma : ℝ) (hpos : 0 < gamma) (hsmall : gamma ≤ gamma0)
          (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hpos, hsmall.trans hcap⟩
          ∃ (Acc Aop : Set (ShellSequence d)) (cells : ℕ+ → Set (ShellSequence d))
            (Astar : Set (ShellSequence d)) (hStarReg : Astar ⊆ OmegaReg d gamma)
            (Lstar : Astar → Vec d → PathLaw d),
            isClosedCubeEvent hd hg P Acc ∧ isOperatorRateEvent hg P kappa Acc Aop ∧
            (∀ M, MeasurableSet (cells M) ∧ P.toMeasure (cells M) = 1 ∧
              isCurrentsCellEvent hg M (cells M)) ∧
            isFinalSelectionEvent gamma a P (centeredDyadicExitThreshold P hP delta Creg C₀ ep) Astar ∧
            selectedOnEvent hd hg hStarReg Lstar ∧
            IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) Astar hStarReg Lstar ∧
            let E := omegaCur gamma cells Aop Astar Astar
            MeasurableSet E ∧ P.toMeasure E = 1 ∧
            ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
              (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
              ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
                (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L),
                MeasurableSet (E ∩ A) ∧ P.toMeasure (E ∩ A) = 1 ∧
                @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) ∧
                (∀ (j : A) (hj : j.1 ∈ E ∩ A), ∀ x, L j x = Lstar ⟨j.1, hj.1.1.2⟩ x) ∧
                (∀ᵐ j : A ∂P.toMeasure.comap ((↑) : A → ShellSequence d),
                  ∃ hj : j.1 ∈ E ∩ A, L j = Lstar ⟨j.1, hj.1.1.2⟩) ∧
                ∀ (j : A), j.1 ∈ E → ∀ rev : Bool,
                  let jA : A := if rev then ⟨ShellField.negateSequence j.1, (hL.1 j.1).2 j.2⟩ else j
                  let s : OmegaReg d gamma := ⟨jA.1, hAreg jA.2⟩
                  let L2 := Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))
                  selectedFromMovingStarts hd hg s (L jA) ∧
                  (∀ (x : Vec d) (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
                    ∀ (lam : ℝ) (hlam : 0 < lam) (f : C(Vec d, ℝ)),
                      (∀ y ∉ (triadicCube d M : Set (Vec d)), f y = 0) →
                      ∃! u, isZeroKilledResolvent hd hg s 0 (pow_pos zero_lt_three M.val)
                          ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u ∧
                        u x = ∫ w, Viscous.occupationIntegral (triadicCube d M : Set (Vec d)) lam f w
                          ∂(L jA x).toMeasure) ∧
                  (∀ (f : L2) (T : ℝ≥0), 0 < T →
                    ∀ nu : {v : ℝ // 0 < v},
                      ∃ theta D, IsL2PathOrbit (viscous s nu) ⊤ f theta ∧
                        isViscousScalarOn hg s nu T f theta D ∧
                        (∀ theta' D', isViscousScalarOn hg s nu T f theta' D' →
                          Set.EqOn theta' theta (Set.Icc 0 T)) ∧
                        ‖f‖ ^ 2 - ‖theta T‖ ^ 2 = 2 * nu.1 * (∫ t in (0 : ℝ)..(T : ℝ), ‖D t‖ ^ 2)) ∧
                  ∀ (f : L2) (T : ℝ≥0), 0 < T →
                    ∀ thetaStar : ℝ≥0 → L2, IsL2PathOrbit (L jA) ⊤ f thetaStar →
                      (∀ thetaNu : {v : ℝ // 0 < v} → ℝ≥0 → L2,
                        (∀ nu, IsL2PathOrbit (viscous s nu) ⊤ f (thetaNu nu)) →
                        Tendsto (fun nu => thetaNu nu T) (comap Subtype.val (𝓝[Set.Ioi 0] 0))
                          (𝓝 (thetaStar T))) ∧
                      ∀ g : Vec d → ℝ, Measurable g → (∀ᵐ x ∂volume, g x = f x) →
                        let sample := fun w : ContinuousPath (Vec d) => g (w T)
                        let variance := fun x : Vec d =>
                          (∫ w, (sample w) ^ 2 ∂(L jA x).toMeasure) -
                            (∫ w, sample w ∂(L jA x).toMeasure) ^ 2
                        (∀ᵐ x ∂volume, Integrable (fun w => (sample w) ^ 2) (L jA x).toMeasure) ∧
                        Integrable variance volume ∧ ‖f‖ ^ 2 - ‖thetaStar T‖ ^ 2 = ∫ x, variance x := by
  obtain ⟨kappa, hk, gr, hgr, hrcap, hrate⟩ := currents_rate_events_cond h_rate d hd cstar hcstar
  obtain ⟨c, C, delta, Creg, C₀, ep, ge, hc, hC, _, hex⟩ :=
    SpontaneousStochasticity.Event.centeredExitEventExistsStmt_cond d hd cstar hcstar
  obtain ⟨a, gs, ha, hsel⟩ := h_selection.2 d hd cstar hcstar c C hc hC
  let g := min gr (min ge.1 gs.1)
  have hr : g ≤ gr := min_le_left _ _
  have he : g ≤ ge.1 := (min_le_right _ _).trans (min_le_left _ _)
  have hs : g ≤ gs.1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨kappa, hk, g, lt_min hgr (lt_min ge.2.1 gs.2.1), hr.trans hrcap,
    a, delta, Creg, C₀, ep, ha, ?_⟩
  intro gamma hpos hsmall P hP hg
  obtain ⟨Acc, Aop, cells, hAcc, hAccSign, hAop, hcels⟩ := hrate gamma hpos (hsmall.trans hr) P hP
  have hExit m l := hex gamma ⟨hpos, hsmall.trans he⟩ P hP m l
  obtain ⟨Astar, hStarReg, hSign, Lstar, hStar, hSelected, hReady, hLaw, _, _⟩ :=
    hsel gamma ⟨hpos, hsmall.trans hs⟩ P hP delta Creg C₀ ep
      (fun m l => (hExit m l).1) (fun m l => (hExit m l).2.1)
  have hCellFull (M : ℕ+) : MeasurableSet (cells M) ∧ P.toMeasure (cells M) = 1 :=
    ⟨(hcels M).1, (hcels M).2.1⟩
  obtain ⟨hEm, hE1⟩ := currentsEventStmt_cond d gamma cstar P hP cells Aop Astar Astar
    hCellFull hAop.1 hAop.2.1 hStar.1 hStar.2.1 hStar.1 hStar.2.1
  refine ⟨Acc, Aop, cells, Astar, hStarReg, Lstar, hAcc, hAop, hcels, hStar, hSelected,
    hLaw.2.1, hEm, hE1, ?_⟩
  intro viscous hvis A hAreg L hL
  obtain ⟨hm, hp, hmeas, heq, hae⟩ :=
    oplimit_current_event_on_family hd hg P hP hCellFull hAop.1 hAop.2.1
      hStar.1 hStar.2.1 hStar.1 hStar.2.1 hStarReg Lstar hSelected viscous hvis A hAreg L hL
  refine ⟨hm, hp, hmeas, heq, hae, ?_⟩
  intro j hj rev
  -- Apply the occupation interface on the part of the selection locus inside the
  -- closed-cube event. Every current sample lies there, as does its reverse.
  let B := Astar ∩ Acc
  have hBreg : B ⊆ OmegaReg d gamma := Set.inter_subset_left.trans hStarReg
  have hBsign : SignInvariant B := fun s => and_congr (hSign s) (hAccSign s)
  let LB (s : B) := Lstar ⟨s.1, s.2.1⟩
  have hjB : j.1 ∈ B := ⟨hj.1.2, hAop.2.2.1 hj.1.1.2⟩
  have hjCur : j.1 ∈ omegaCur gamma cells Aop B Astar := ⟨⟨hj.1.1, hjB⟩, hj.2⟩
  have hinv := Invariance.dissInvarianceIiStmt_cond
  have hdiss := Scalar.dissipationStmt_cond hinv (Energyform.dissResolventStmt_cond hinv)
    Energyform.dissCutoffStmt_cond Energyform.dissTestExtensionStmt_cond
  exact oplimit_current_event_path_clauses_cond h_selection Occupation.occupationModulusIStmt_cond
    hdiss hd hg P hAcc Set.inter_subset_right hBsign hBreg LB
    (fun s => hSelected ⟨s.1, s.2.1⟩) (fun s => hReady ⟨s.1, s.2.1⟩)
    viscous hvis A hAreg L hL j hjCur rev

end SpontaneousStochasticity.CurrentOperatorLimit
