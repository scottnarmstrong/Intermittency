module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Interfaces.Current
public import SpontaneousStochasticity.Interfaces.Twoform
public import SpontaneousStochasticity.Current.HolderExtension
public import SpontaneousStochasticity.Current.DyadicIndex
public import SpontaneousStochasticity.Smoothrate.ViscousOperator
import SpontaneousStochasticity.Current.ArbitraryViscosities
import SpontaneousStochasticity.Current.Comparison
import SpontaneousStochasticity.Current.CurrentsI
import SpontaneousStochasticity.Current.EnergyResults
import SpontaneousStochasticity.Current.PairingRates
import SpontaneousStochasticity.Current.RelaxationUpper
import SpontaneousStochasticity.Current.TrialForm
import SpontaneousStochasticity.CurrentOperatorLimit.Assembly.CommonEvent
import SpontaneousStochasticity.CurrentOperatorLimit.Event
import SpontaneousStochasticity.CurrentOperatorLimit.OperatorRate

/-! # Source-selected operator and current rates on the common event -/

public section

namespace SpontaneousStochasticity.CurrentOperatorLimit

open Algsuperdiff.Section4.Support
open SpontaneousStochasticity.Current
open Cellprob Filter Homogenization MeasureTheory Resolvent Smoothrate TopologicalSpace
open Interfaces.Closed Interfaces.Current Interfaces.Event Interfaces.Occupation
open Interfaces.Oplimit Interfaces.Smoothrate Interfaces.Twoform
open scoped Distributions ENNReal Topology

private theorem current_comparison_weak_limit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {X Z : ℕ → H} {v : H} {C p : ℝ} (hp : 0 < p)
    {nu : ℕ → ℝ} (hnu : Tendsto nu atTop (𝓝 0))
    (hclose : ∀ᶠ n in atTop, ‖X n - Z n‖ ≤ C * nu n ^ p)
    (hX : ∀ F, Tendsto (fun n => inner ℝ F (X n)) atTop (𝓝 (inner ℝ F v))) :
    ∀ F, Tendsto (fun n => inner ℝ F (Z n)) atTop (𝓝 (inner ℝ F v)) := by
  have hrate := (hnu.rpow_const_nhds_zero hp).const_mul C
  rw [mul_zero] at hrate
  have hnorm : Tendsto (fun n => ‖Z n - X n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
      (Eventually.of_forall fun _ => norm_nonneg _)
      (hclose.mono fun n hn => (norm_sub_rev (Z n) (X n)).trans_le hn)
  have hz : Tendsto (fun n => Z n - X n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  intro F
  have hinner := (tendsto_const_nhds (x := F)).inner (𝕜 := ℝ) hz
  simpa only [inner_zero_right, add_zero, inner_sub_right, add_sub_cancel] using (hX F).add hinner

/-- On the common event of `sections/10-currents.tex:209`, the exponent from
Proposition 2.5(ii) gives the two-sign unit-discount smoothing and operator rate
(lines 213–228), part (i) of the currents proposition (`sections/02-ideas.tex:310–318`),
and the comparison and arbitrary-current estimates
(`sections/10-currents.tex:328–344`). The dyadic subsequence is fixed before
choosing the signs, discounts, loads, or trials. -/
theorem currents_rate_and_limits_cond
    (h_rate : Interfaces.Bilinear.rateIIStmt) (h_selection : selectionPropStmt)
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
                                      (nu n).1 ^ (rho * (alpha - beta) / 4) + (nu n).1 ^ (rho / 4)) := by
  obtain ⟨kappa, hk, g, hg0, hcap, a, delta, Creg, C₀, ep, ha, hevents⟩ :=
    currents_common_event_cond h_rate h_selection d hd cstar hcstar
  refine ⟨kappa, hk, g, hg0, hcap, a, delta, Creg, C₀, ep, ha, ?_⟩
  intro gamma hpos hsmall P hP hg
  obtain ⟨Acc, Aop, cells, Astar, _, _, hAcc, hOp, hCells, hStar, _, _, hEm, hE1, _⟩ :=
    hevents gamma hpos hsmall P hP
  have hcell M := (hCells M).2.2
  refine ⟨Acc, Aop, cells, Astar, hAcc, hOp, hCells, hStar, hEm, hE1, ?_⟩
  intro j hj
  refine ⟨oplimit_smoothing_and_rate hd hg P kappa hk.1 hAcc hOp hcell j hj, ?_, ?_, ?_⟩
  · exact currentsIStmt_cond operatorRateLemmaStmt_cond d hd gamma hg P kappa hk.1
      cells Acc Aop Astar Astar hAcc hOp hcell j hj
  · exact operatorRateLemmaStmt_cond d hd gamma hg P kappa hk.1
      cells Acc Aop Astar Astar hAcc hOp hcell j hj
  · intro M
    obtain ⟨indices, Kbar, hmono, hb, hi⟩ :=
      currentsBoundedViscositiesStmt_cond d gamma hg cells Aop Astar Astar hcell j hj M
    refine ⟨indices, Kbar, hmono, hb, hi, ?_⟩
    intro reverse sample Q H rho Rpos Rzero hPos hZero
    constructor
    · intro lam hlam S hS nu trial hnu Xseq q bound hbound
      obtain ⟨C, comparison, hq, hclose⟩ :=
        SpontaneousStochasticity.Current.currents_comparison_potentials_cond operatorRateLemmaStmt_cond
          hd hg P hk.1 cells Acc Aop Astar Astar hAcc hOp hcell j hj reverse M
          Rpos Rzero hPos hZero lam hlam S hS nu trial hnu hbound
      have hbudget n : ENNReal.ofReal (lam * ‖Xseq n‖ ^ 2) +
          currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2 ≤ bound :=
        le_iSup (fun k => ENNReal.ofReal (lam * ‖Xseq k‖ ^ 2) +
          currentEnergy hg sample (nu k) (trial k).1.toH1Function (trial k).2) n
      refine ⟨fun n => (SpontaneousStochasticity.Current.current_trial_residual_sq_le hg sample
        (nu n) (trial n).1.toH1Function (trial n).2).trans
          (mul_le_mul_right ((le_add_left le_rfl).trans (hbudget n)) _),
        C, comparison, hq, hclose, ?_⟩
      intro X hX
      have hlim := SpontaneousStochasticity.Current.currents_mosco_liminf hg cells Aop Astar Astar
        j hj reverse M lam hlam (Rpos lam) (Rzero lam) S (hPos lam hlam) (hZero lam hlam)
        hS nu hnu Xseq X hX
      rw [← SpontaneousStochasticity.Current.current_coe_ennreal_liminf] at hlim
      have hmin n : loadsForm hg sample (nu n) lam (Xseq n) ≤ bound := by
        have hn : lam • (WithLp.ofLp (Xseq n)).2 = (trial n).2.1.2 := by
          change lam • (lam⁻¹ • (trial n).2.1.2) = _
          rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
        exact (SpontaneousStochasticity.Current.current_loadsForm_le_trial hg sample (nu n)
          lam (Xseq n) (trial n) rfl hn.symm).trans (hbudget n)
      have hrho : 0 < rho / 2 := by
        have hd' : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
        exact div_pos (div_pos hk.1 (mul_pos (by norm_num) hd')) (by norm_num)
      exact ⟨hlim.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (liminf_le_of_frequently_le' (Frequently.of_forall hmin))),
        current_comparison_weak_limit hrho hnu hclose hX⟩
    · intro lam hlam S hS u w nu trial htrial
      refine ⟨limitCurrentExistsUniqueStmt_proved d hd gamma hg P kappa hk.1
        cells Acc Aop Astar Astar hAcc hOp hcell j hj reverse M u w nu trial htrial, ?_, ?_⟩
      · exact currents_arbitrary_limit_cond operatorRateLemmaStmt_cond hd hg P hk.1
          cells Acc Aop Astar Astar hAcc hOp hcell j hj reverse M lam hlam hmono hb hi
          Rpos Rzero hPos hZero S hS u w nu trial htrial
      · intro beta alpha hbeta hba halpha
        exact SpontaneousStochasticity.Current.currents_comparison_pairing_bound_cond
          operatorRateLemmaStmt_cond hd hg P hk.1 cells Acc Aop Astar Astar hAcc hOp hcell
          j hj reverse M lam hlam hbeta hba halpha hmono hb hi Rpos Rzero hPos hZero S hS u w nu trial htrial

end SpontaneousStochasticity.CurrentOperatorLimit
