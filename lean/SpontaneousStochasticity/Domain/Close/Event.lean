module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.CurrentOperatorLimit.Assembly.CommonEvent
import SpontaneousStochasticity.Shell.Actions

/-! # The common current event restricted to a supplied inviscid family -/

public section

namespace SpontaneousStochasticity.Domain

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open Interfaces.Closed Interfaces.Oplimit

private theorem domain_sign_core_full {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {A : Set (ShellSequence d)} (hAm : MeasurableSet A) (hAp : P.toMeasure A = 1) :
    let B := A ∩ ShellField.negateSequence ⁻¹' A
    SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 := by
  intro B
  have hn := Shell.measurePreserving_negate hP
  have hm := hAm.preimage hn.measurable
  have hp := (hn.measure_preimage hAm.nullMeasurableSet).trans hAp
  have hB := hAm.inter hm
  refine ⟨fun j => ?_, hB, (mem_ae_iff_prob_eq_one hB).1 (Filter.inter_mem
    ((mem_ae_iff_prob_eq_one hAm).2 hAp) ((mem_ae_iff_prob_eq_one hm).2 hp))⟩
  change (ShellField.negateSequence j ∈ A ∧
    ShellField.negateSequence (ShellField.negateSequence j) ∈ A) ↔
      (j ∈ A ∧ ShellField.negateSequence j ∈ A)
  have he : ShellField.negateSequence (ShellField.negateSequence j) = j := by
    funext n
    apply ShellField.ext
    intro x
    simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]
  rw [he, and_comm]

/-- Restrict the common event `p.currents` (event) to both signs on the supplied inviscid locus,
using the statements `p.rate`(ii) and `p.selection`. -/
theorem domain_common_event_cond
    (h_rate : Interfaces.Bilinear.rateIIStmt)
    (h_selection : Interfaces.Event.selectionPropStmt)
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
            ∀ M, isCurrentsCellEvent hg M (cells M) ∧ B ⊆ cells M := by
  obtain ⟨_, _, g, hg, hcap, _, _, _, _, _, _, hev⟩ :=
    CurrentOperatorLimit.currents_common_event_cond h_rate h_selection d hd cstar hcstar
  refine ⟨⟨g, hg, hcap⟩, ?_⟩
  intro gamma hg0 P hP
  dsimp only
  intro A hAreg L hL
  obtain ⟨Acc, Aop, cells, Astar, _, _, hAcc, hop, hc, _, _, _, hm, hprob, _⟩ :=
    hev gamma hg0.1 hg0.2 P hP
  let E := omegaCur gamma cells Aop Astar Astar
  let F := E ∩ A
  have hFm : MeasurableSet F := hm.inter hL.2.1
  have hFp : P.toMeasure F = 1 := (mem_ae_iff_prob_eq_one hFm).1
    (Filter.inter_mem ((mem_ae_iff_prob_eq_one hm).2 hprob)
      ((mem_ae_iff_prob_eq_one hL.2.1).2 hL.2.2.1))
  let B := F ∩ ShellField.negateSequence ⁻¹' F
  let Acc' := Acc ∩ ShellField.negateSequence ⁻¹' Acc
  obtain ⟨hsB, hmB, hpB⟩ := domain_sign_core_full hP hFm hFp
  obtain ⟨hsAcc, hmAcc, hpAcc⟩ := domain_sign_core_full hP hAcc.1 hAcc.2.1
  have hFA : F ⊆ Acc := fun j hj => hop.2.2.1 hj.1.1.1.2
  refine ⟨B, Acc', cells, fun _ hj => hj.1.2, hsB, hmB, hpB, ?_, hsAcc, ?_, ?_⟩
  · exact ⟨hmAcc, hpAcc, Set.inter_subset_left.trans hAcc.2.2.1, fun j hj => hAcc.2.2.2 j hj.1⟩
  · exact fun _ hj => ⟨hFA hj.1, hFA hj.2⟩
  · intro M
    exact ⟨(hc M).2.2, fun _ hj => Set.mem_iInter.mp hj.1.1.1.1.1.2 M⟩

end SpontaneousStochasticity.Domain
