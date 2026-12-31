module

public import SpontaneousStochasticity.Current.DyadicIndex
public import SpontaneousStochasticity.Current.HolderExtension
public import SpontaneousStochasticity.Interfaces.Reinsert
public import SpontaneousStochasticity.Interfaces.Scalar
public import SpontaneousStochasticity.Interfaces.Twoform
public import SpontaneousStochasticity.Smoothrate.ViscousOperator
import SpontaneousStochasticity.Credit.CascadeR.Rate
import SpontaneousStochasticity.Credit.CascadeR.Selection
import SpontaneousStochasticity.Credit.Closed
import SpontaneousStochasticity.Credit.Discharge.FormInterfaces2
import SpontaneousStochasticity.Credit.Discharge.OperatorInterfaces1
import SpontaneousStochasticity.Credit.Pass3.Exports
import SpontaneousStochasticity.CurrentOperatorLimit.Assembly.CommonEvent
import SpontaneousStochasticity.CurrentOperatorLimit.Assembly.Consequences
import SpontaneousStochasticity.CurrentOperatorLimit.Assembly.RateEvents
import SpontaneousStochasticity.CurrentOperatorLimit.PathClauses
import SpontaneousStochasticity.Domain.Close.Event
import SpontaneousStochasticity.Smoothrate.OperatorRate
import SpontaneousStochasticity.Strongrate.Exports

/-! # Consequences of joint reinsertion -/

public section

namespace SpontaneousStochasticity.CascadeR

open Algsuperdiff.Frozen.Assumptions
open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support
open Cellprob Filter Resolvent Smoothrate TopologicalSpace
open DivergenceFormProcess.Form.ZeroTraceSobolev
open MarkovProcess
open Set
open Interfaces.Closed Interfaces.Current Interfaces.Event Interfaces.Occupation
open Interfaces.Gridselect Interfaces.Lpselect
open Interfaces.Oplimit
open Interfaces.Smoothrate
open Interfaces.Scalar Interfaces.Tight
open Interfaces.Twoform
open SpontaneousStochasticity.Current
open SpontaneousStochasticity.CurrentOperatorLimit
open SpontaneousStochasticity.Domain
open SpontaneousStochasticity.Smoothrate
open scoped Distributions ENNReal Topology
open scoped NNReal

theorem currents_common_event_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt)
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
                        Integrable variance volume ∧ ‖f‖ ^ 2 - ‖thetaStar T‖ ^ 2 = ∫ x, variance x :=
  CurrentOperatorLimit.currents_common_event_cond (rateIIStmt_givenR_cond hR)
    (selectionPropStmt_givenR_cond hR) d hd cstar hcstar

theorem currents_rate_and_limits_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ kappa : ℝ, Interfaces.Common.isResolventRateExponent d cstar kappa ∧
      ∃ (gamma0 : ℝ), 0 < gamma0 ∧ ∃ hcap : gamma0 ≤ 1 / 32,
        ∃ (a delta Creg C₀ ep : ℝ), 0 < a ∧
        ∀ (gamma : ℝ) (hpos : 0 < gamma) (hsmall : gamma ≤ gamma0)
          (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hpos, hsmall.trans hcap⟩
          ∃ (Acc Aop : Set (ShellSequence d)) (cells : ℕ+ → Set (ShellSequence d))
            (Astar : Set (ShellSequence d)),
            isClosedCubeEvent hd hg P Acc ∧ isOperatorRateEvent hg P kappa Acc Aop ∧
            (∀ M, MeasurableSet (cells M) ∧ P.toMeasure (cells M) = 1 ∧
              isCurrentsCellEvent hg M (cells M)) ∧
            isFinalSelectionEvent gamma a P (centeredDyadicExitThreshold P hP delta Creg C₀ ep) Astar ∧
            let E := omegaCur gamma cells Aop Astar Astar
            MeasurableSet E ∧ P.toMeasure E = 1 ∧
            ∀ (j : OmegaReg d gamma), j.1 ∈ E →
              (∀ M : ℕ+,
               let r := (3 : ℝ) ^ M.val
               let Q := openCube (0 : Vec d) r
               ∃ (R : Bool → ScalarL2 Q →L[ℝ] ScalarL2 Q) (A : ℝ), 0 ≤ A ∧
                 ∀ rev : Bool,
                   let k := if rev then killedNegateSample j else j
                   isStrongKilledResolventLimit hg k 0 r ⟨1, one_pos⟩ (R rev) ∧
                   operatorSmoothingAt hg k M (R rev) A ∧
                   ∀ (lam : Set.Ioi (0 : ℝ)) (S : ScalarL2 Q →L[ℝ] ScalarL2 Q),
                     isStrongKilledResolventLimit hg k 0 r lam S →
                     ∃ C : ℝ, 0 ≤ C ∧ ∀ (nu : Set.Ioi (0 : ℝ)), nu.1 ≤ 1 →
                       ‖smoothrateViscousOperator hg k 0 r nu lam - S‖ ≤
                         C * nu.1 ^ (kappa / (24 * (d : ℝ)))) ∧
              (∀ (reverse : Bool),
               let sample := if reverse then killedNegateSample j else j
               ∀ (M : ℕ+) (lam : ℝ), 0 < lam →
                 let Q := triadicCube d M
                 let H := ScalarL2 (Q : Set (Vec d))
                 ∀ (nu : ℕ → {r : ℝ // 0 < r}) (trial : ℕ → DirichletTrial Q) (u w : H),
                   Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
                   (∀ f : H,
                     Tendsto (fun n => ∫ x in (Q : Set (Vec d)),
                       (trial n).1.toH1Function.toFun x * f x) atTop
                       (𝓝 (∫ x in (Q : Set (Vec d)), u x * f x)) ∧
                     Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.2 x * f x) atTop
                       (𝓝 (∫ x in (Q : Set (Vec d)), w x * f x))) →
                   let energy := fun n => currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2
                   ENNReal.ofReal (lam * ‖u‖ ^ 2 + lam⁻¹ * ‖w‖ ^ 2) + 2 * currentRelaxation hg sample u w ≤
                     liminf (fun n => ENNReal.ofReal
                       (lam * ‖(trial n).1.toH1Function.toScalarL2‖ ^ 2 + lam⁻¹ * ‖(trial n).2.1.2‖ ^ 2) +
                         energy n) atTop ∧
                   ((⨆ n, energy n) < ⊤ → ∃ J, isLimitCurrent hg sample u J ∧ IsCurrentLimit trial J)) ∧
              (∀ (reverse : Bool) (M : ℕ+),
                let sample := if reverse then killedNegateSample j else j
                let H := ScalarL2 (triadicCube d M : Set (Vec d))
                ∀ (Rpos : ℝ → {r : ℝ // 0 < r} → H →L[ℝ] H) (Rzero : ℝ → H →L[ℝ] H),
                  (∀ lam, ∀ h : 0 < lam, ∀ nu, isViscousKilledOperator hg sample M lam h.le nu (Rpos lam nu)) →
                  (∀ lam, ∀ h : 0 < lam,
                    isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, h⟩ (Rzero lam)) →
                  ∀ lam > 0, ∃ C : ℝ, ∀ nu : {r : ℝ // 0 < r}, nu.1 ≤ 1 →
                    ‖Rpos lam nu - Rzero lam‖ ≤ C * nu.1 ^ (kappa / (24 * (d : ℝ)))) ∧
              ∀ M : ℕ+,
                ∃ (indices : ℕ → ℕ) (Kbar : ℝ≥0∞), StrictMono indices ∧ Kbar < ⊤ ∧
                  (∀ n, cellDyadicFactor hg j (originCube d M.val) (indices n) ≤ Kbar) ∧
                  ∀ reverse : Bool,
                    let sample := if reverse then killedNegateSample j else j
                    let Q := triadicCube d M
                    let H := ScalarL2 (Q : Set (Vec d))
                    let rho := kappa / (24 * (d : ℝ))
                    ∀ (Rpos : ℝ → {r : ℝ // 0 < r} → H →L[ℝ] H) (Rzero : ℝ → H →L[ℝ] H),
                    (∀ a, ∀ h : 0 < a, ∀ v, isViscousKilledOperator hg sample M a h.le v (Rpos a v)) →
                    (∀ a, ∀ h : 0 < a, isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨a, h⟩ (Rzero a)) →
                    (∀ (lam : ℝ) (hlam : 0 < lam) (S : H →L[ℝ] H),
                     isStrongKilledResolventLimit hg (killedNegateSample sample) 0
                       ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
                     ∀ (nu : ℕ → {r : ℝ // 0 < r}) (trial : ℕ → DirichletTrial Q),
                     Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
                     let Xseq := fun n => (WithLp.toLp 2 ((trial n).1.toH1Function.toScalarL2,
                       lam⁻¹ • (trial n).2.1.2) : LoadPair (Q : Set (Vec d)))
                     let q := fun X => twoLoadConjugate (twoLoadOperator lam (Rzero lam) S) X
                     let bound := ⨆ n, ENNReal.ofReal (lam * ‖Xseq n‖ ^ 2) +
                       currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2
                     bound < ⊤ →
                     (∀ n, eLpNorm
                        (currentResidual hg sample (trial n).1.toH1Function (trial n).2)
                        2 (volume.restrict (Q : Set (Vec d))) ^ 2 ≤ ENNReal.ofReal (nu n).1 * bound) ∧
                     ∃ (C : ℝ) (comparison : ℕ → LoadPair (Q : Set (Vec d))),
                       (∀ n, q (comparison n) ≤ (bound : EReal)) ∧
                       (∀ᶠ n in atTop, ‖Xseq n - comparison n‖ ≤ C * Real.sqrt bound.toReal *
                         (nu n).1 ^ (rho / 2)) ∧
                       ∀ X : LoadPair (Q : Set (Vec d)),
                         (∀ F, Tendsto (fun n => inner ℝ F (Xseq n)) atTop (𝓝 (inner ℝ F X))) →
                         q X ≤ (bound : EReal) ∧
                         ∀ F, Tendsto (fun n => inner ℝ F (comparison n)) atTop (𝓝 (inner ℝ F X))) ∧
                    ∀ (lam : ℝ) (hlam : 0 < lam) (S : H →L[ℝ] H),
                      isStrongKilledResolventLimit hg (killedNegateSample sample) 0
                        ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
                      ∀ (u w : H) (nu : ℕ → {r : ℝ // 0 < r}) (trial : ℕ → DirichletTrial Q),
                        IsBoundedEnergyTrialSequence hg sample u w nu trial →
                        (∃! J, isLimitCurrent hg sample u J) ∧
                        (∀ J, isLimitCurrent hg sample u J → IsCurrentLimit trial J) ∧
                        ∀ (beta alpha : ℝ), 5 * gamma / 8 < beta → beta < alpha → alpha < gamma →
                          let Xseq := fun n => (WithLp.toLp 2 ((trial n).1.toH1Function.toScalarL2,
                            lam⁻¹ • (trial n).2.1.2) : LoadPair (Q : Set (Vec d)))
                          let q := twoLoadConjugate (twoLoadOperator lam (Rzero lam) S)
                          let B := ⨆ n, ENNReal.ofReal (lam * ‖Xseq n‖ ^ 2) +
                            currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2
                          ∃ (Z : ℕ → LoadPair (Q : Set (Vec d)))
                            (T : ℕ → currentHolderClosure (Q : Set (Vec d)) beta →ₗ[ℝ] ℝ),
                            (∀ n, q (Z n) ≤ (B : EReal)) ∧
                            (∀ n V F, CurrentTestApproximation (Q : Set (Vec d)) beta V.1 F →
                              Tendsto (fun m => currentSmoothTestPairing (WithLp.ofLp (Z n)).1 (F m)) atTop (𝓝 (T n V))) ∧
                            ∀ (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ)),
                              ∃ (V : currentHolderClosure (Q : Set (Vec d)) beta) (C : ℝ),
                                V.1 = (fun x k => anchoredStream hg sample x i k * psi x) ∧ 0 ≤ C ∧
                                ∀ᶠ n in atTop,
                                  |(∫ x in (Q : Set (Vec d)), vecDot ((trial n).1.toH1Function.grad x) (V.1 x)) - T n V| ≤
                                    C * Real.sqrt B.toReal * ((1 + (current_dyadic_index (nu n).1 : ℝ)) ^ 2 *
                                      (nu n).1 ^ (rho * (alpha - beta) / 4) + (nu n).1 ^ (rho / 4)) :=
  CurrentOperatorLimit.currents_rate_and_limits_cond (rateIIStmt_givenR_cond hR)
    (selectionPropStmt_givenR_cond hR) d hd cstar hcstar

theorem currents_rate_events_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ kappa : ℝ, Interfaces.Common.isResolventRateExponent d cstar kappa ∧
      ∃ (gamma0 : ℝ), 0 < gamma0 ∧ ∃ hcap : gamma0 ≤ 1 / 32,
        ∀ (gamma : ℝ) (hpos : 0 < gamma) (hsmall : gamma ≤ gamma0)
          (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
          let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hpos, hsmall.trans hcap⟩
          ∃ (Acc Aop : Set (ShellSequence d)) (cells : ℕ+ → Set (ShellSequence d)),
            isClosedCubeEvent hd hg P Acc ∧ SignInvariant Acc ∧
            isOperatorRateEvent hg P kappa Acc Aop ∧
            ∀ M, MeasurableSet (cells M) ∧ P.toMeasure (cells M) = 1 ∧
              isCurrentsCellEvent hg M (cells M) :=
  CurrentOperatorLimit.currents_rate_events_cond (rateIIStmt_givenR_cond hR) d hd cstar hcstar

theorem oplimit_current_event_path_clauses_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    {cells : ℕ+ → Set (ShellSequence d)} {Acc Aop Astar Adiss : Set (ShellSequence d)}
    (hAcc : isClosedCubeEvent hd hg P Acc) (hStarAcc : Astar ⊆ Acc)
    (hStarSign : SignInvariant Astar) (hStarReg : Astar ⊆ OmegaReg d gamma)
    (Lstar : Astar → Vec d → PathLaw d) (hStar : selectedOnEvent hd hg hStarReg Lstar)
    (hReady : ∀ j : Astar,
      killedResolventsConverge hd hg ⟨j.1, hStarReg j.2⟩ ∧
        viscousTightFromCompacts hd hg ⟨j.1, hStarReg j.2⟩)
    (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d)
    (hvis : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L)
    (j : A) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss) (rev : Bool) :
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
          Integrable variance volume ∧ ‖f‖ ^ 2 - ‖thetaStar T‖ ^ 2 = ∫ x, variance x :=
  CurrentOperatorLimit.oplimit_current_event_path_clauses_cond (selectionPropStmt_givenR_cond hR)
    Occupation.occupationModulusIStmt_holds Scalar.dissipationStmt_holds (d := d) hd
    (gamma := gamma) hg P (cells := cells) (Acc := Acc) (Aop := Aop) (Astar := Astar)
    (Adiss := Adiss) hAcc hStarAcc hStarSign hStarReg Lstar hStar hReady viscous hvis A hAreg L hL
    j hj rev

theorem operatorRateStmt_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt) :
    operatorRateStmt :=
  Smoothrate.operatorRateStmt_cond Strongrate.strongRateSignedPairingStmt_holds
    Closed.closedCubeStmt_holds Closed.closedCubeStrongOperatorStmt_holds
    (rateStmt_givenR_cond hR)

theorem domain_common_event_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hg0 : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg0.1, hg0.2.trans gamma0.2.2⟩
        ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
          (L : A → Vec d → PathLaw d),
          IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L →
          ∃ (B Acc : Set (ShellSequence d)) (cells : ℕ+ → Set (ShellSequence d)),
            B ⊆ A ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
            isClosedCubeEvent hd hg P Acc ∧ SignInvariant Acc ∧ B ⊆ Acc ∧
            ∀ M, isCurrentsCellEvent hg M (cells M) ∧ B ⊆ cells M :=
  Domain.domain_common_event_cond (rateIIStmt_givenR_cond hR) (selectionPropStmt_givenR_cond hR) d
    hd cstar hcstar

end SpontaneousStochasticity.CascadeR
