module

public import SpontaneousStochasticity.Stopped.Transition
import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # The killed transition tested against past observables -/

public section

namespace SpontaneousStochasticity.Stopped

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open Interfaces.Closed Interfaces.Event Interfaces.Gridselect Interfaces.Killedgraph
open Interfaces.Occupation Interfaces.Oplimit
open scoped Distributions ENNReal NNReal

noncomputable section

variable {d : ℕ}

theorem norm_stopped_mean_le (L : Vec d → PathLaw d) (Q : Set (Vec d))
    (t : ℝ≥0) (g : Vec d → ℝ) {c : ℝ} (hc : 0 ≤ c) (hgc : ∀ y, ‖g y‖ ≤ c) (y : Vec d) :
    ‖∫ v, stoppedObservation Q g t v ∂(L y).toMeasure‖ ≤ c := by
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := (L y).toMeasure)
      (ae_of_all _ (norm_stoppedObservation_le hc hgc (Q := Q) t)))

/-- The selected killed kernel, written as an integral on ambient paths, is Borel in
the starting point. The hypothesis is `l.killed.graph` (semigroup). -/
theorem measurable_stopped_mean_cond (h_semigroup : killedGraphSemigroupStmt)
    (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (hA : Astar ⊆ OmegaReg d gamma) (L : Astar → Vec d → PathLaw d) (hsign : SignInvariant Astar)
    (hsel : selectedOnEvent hd hg hA L)
    (huni : ∀ j : Astar, Interfaces.Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j))
    (j : Astar) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss) (reverse : Bool)
    (M : ℕ+) (t : ℝ≥0) (g : Vec d → ℝ) (hgm : Measurable g)
    (hgb : ∃ c : ℝ, ∀ y, ‖g y‖ ≤ c) :
    let signed : Astar :=
      if reverse then ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩ else j
    Measurable (fun y => ∫ v, stoppedObservation (triadicCube d M) g t v ∂(L signed y).toMeasure) := by
  intro signed
  let Q := triadicCube d M
  obtain ⟨hi, _, hm, _⟩ :=
    h_semigroup d hd gamma hg cells Aop Astar Adiss hA L hsign hsel huni j hj reverse M t g hgm hgb
  change Measurable (fun y => pathTransition (L signed) Q t ((Q : Set (Vec d)).indicator g) y (hi y)) at hm
  have heq (y : Vec d) :
      pathTransition (L signed) Q t ((Q : Set (Vec d)).indicator g) y (hi y) =
        ∫ v, stoppedObservation Q g t v ∂(L signed y).toMeasure := by
    let S := {v : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) v}
    have hS : MeasurableSet S := ContinuousPath.measurableSet_lt_exitTime (Q : Set (Vec d)) Q.isOpen t
    change (∫ v in S, (Q : Set (Vec d)).indicator g (v t) ∂(L signed y).toMeasure) = _
    have hEq : (∫ v in S, (Q : Set (Vec d)).indicator g (v t) ∂(L signed y).toMeasure) =
        ∫ v in S, g (v t) ∂(L signed y).toMeasure :=
      setIntegral_congr_fun hS fun v hv =>
        indicator_of_mem (ContinuousPath.mem_of_lt_exitTime (Q : Set (Vec d)) v t hv) g
    rw [hEq, ← integral_indicator hS]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by
      classical
      by_cases hw : (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set (Vec d)) w
      · rw [indicator_of_mem (show w ∈ S from hw), stoppedObservation, ite_eq_left hw]
      · rw [indicator_of_notMem (show w ∉ S from hw), stoppedObservation, ite_eq_right hw]
  simpa only [heq] using hm

/-- Killed transitions under any stopped-test solution. The multiplier can be any
bounded past-measurable real function. Inputs are e.killed.identification,
`l.killed.graph` (exit measurable) and `l.killed.graph` (semigroup). -/
theorem stopped_transition_cond (h_killed : killedIdentificationStmt)
    (h_exit : killedGraphExitMeasurableStmt) (h_semigroup : killedGraphSemigroupStmt)
    [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)}
    (cells : ℕ+ → Set (ShellSequence d)) (Acc Aop Astar Adiss : Set (ShellSequence d))
    (hAcc : isClosedCubeEvent hd hg P Acc) (hStarAcc : Astar ⊆ Acc)
    (hA : Astar ⊆ OmegaReg d gamma) (L : Astar → Vec d → PathLaw d) (hsign : SignInvariant Astar)
    (hsel : selectedOnEvent hd hg hA L)
    (huni : ∀ j : Astar, Interfaces.Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j))
    (j : Astar) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss) (reverse : Bool) (M : ℕ+)
    (law : PathLaw d) :
    let signed : Astar :=
      if reverse then ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩ else j
    (∀ (lam : ℝ) (hlam : 0 < lam) (f : 𝓓(triadicCube d M, ℝ)) (u : C(Vec d, ℝ)),
      isZeroKilledResolvent hd hg ⟨signed.1, hA signed.2⟩ 0 (pow_pos zero_lt_three M.val)
        ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) ⟨⇑f, f.continuous⟩) u →
      Martingale (stoppedPotentialProcess (triadicCube d M) lam u ⟨⇑f, f.continuous⟩)
        ContinuousPath.canonicalFiltration law.toMeasure) →
    ∀ (s t : ℝ≥0) (Z : ContinuousPath (Vec d) → ℝ),
      Measurable[ContinuousPath.canonicalFiltration s] Z →
      (∃ b : ℝ, ∀ w, ‖Z w‖ ≤ b) →
      ∀ (g : Vec d → ℝ), Measurable g → (∃ c : ℝ, ∀ y, ‖g y‖ ≤ c) →
      (∫ w, Z w * stoppedObservation (triadicCube d M) g (s + t) w ∂law.toMeasure) =
        ∫ w, Z w * (if (s : ℝ≥0∞) < ContinuousPath.exitTime (triadicCube d M : Set _) w then
          ∫ v, stoppedObservation (triadicCube d M) g t v ∂(L signed (w s)).toMeasure else 0)
          ∂law.toMeasure := by
  intro signed htests s t Z hZ ⟨b, hb⟩ g hgm ⟨c, hc⟩
  let Q := triadicCube d M
  let μ := law.toMeasure
  let F := ContinuousPath.canonicalFiltration (alpha := Vec d)
  let A := stoppedObservation (Q : Set (Vec d)) g (s + t)
  let K (y : Vec d) := ∫ v, stoppedObservation Q g t v ∂(L signed y).toMeasure
  let B (w : ContinuousPath (Vec d)) :=
    if (s : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set (Vec d)) w then K (w s) else 0
  have hK : Measurable K :=
    measurable_stopped_mean_cond h_semigroup hd hg cells Aop Astar Adiss hA L hsign hsel huni j hj
      reverse M t g hgm ⟨c, hc⟩
  have hc0 := (norm_nonneg (g 0)).trans (hc 0)
  have hAint : Integrable A μ := Integrable.of_bound
    ((measurable_stoppedObservation_joint Q.isOpen hgm).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable c
    (ae_of_all _ (norm_stoppedObservation_le hc0 hc _))
  have hBm : Measurable[F s] B :=
    Measurable.ite (stopped_survival_past_cond h_exit M s)
      (hK.comp (ContinuousPath.measurable_coordinateProcess_canonicalFiltration s)) measurable_const
  have hBbound (w : ContinuousPath (Vec d)) : ‖B w‖ ≤ c := by
    unfold B
    split
    · exact norm_stopped_mean_le (L signed) Q t g hc0 hc _
    · simpa only [norm_zero] using hc0
  have hBint : Integrable B μ := Integrable.of_bound ((hBm.mono (F.le s) le_rfl).aestronglyMeasurable)
    c (ae_of_all _ hBbound)
  have hBE : B =ᵐ[μ] μ[A | F s] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hAint (fun _ _ _ => hBint.integrableOn)
      ?_ hBm.stronglyMeasurable.aestronglyMeasurable
    intro E hE _
    exact (stopped_transition_event_cond h_killed h_exit hd hg hAcc hA L hsel signed
      (hStarAcc signed.2) M law htests s t E hE g hgm c hc0 hc).symm
  have hp := condExp_stronglyMeasurable_mul_of_bound (F.le s) hZ.stronglyMeasurable hAint
    b (ae_of_all _ hb)
  change (∫ w, (Z * A) w ∂μ) = ∫ w, (Z * B) w ∂μ
  calc
    _ = ∫ w, μ[Z * A | F s] w ∂μ := (integral_condExp (F.le s)).symm
    _ = ∫ w, (Z * μ[A | F s]) w ∂μ := integral_congr_ae hp
    _ = _ := integral_congr_ae (Filter.EventuallyEq.rfl.mul hBE.symm)

end

end SpontaneousStochasticity.Stopped
