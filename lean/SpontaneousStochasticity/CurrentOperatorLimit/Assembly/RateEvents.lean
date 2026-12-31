module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.Credit.Discharge.OperatorInterfaces1
import SpontaneousStochasticity.Provider.OmegaRegProperties
import SpontaneousStochasticity.Shell.Actions

/-! # Rate and cell events for the currents proposition -/

public section

namespace SpontaneousStochasticity.CurrentOperatorLimit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open Interfaces.Closed Interfaces.Oplimit Interfaces.Smoothrate
open scoped ENNReal

private theorem current_closed_event_both_signs {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {E : Set (ShellSequence d)} (hE : isClosedCubeEvent hd hg P E) :
    let F := E ∩ ShellField.negateSequence ⁻¹' E
    isClosedCubeEvent hd hg P F ∧ SignInvariant F := by
  intro F
  have hn := Shell.measurePreserving_negate hP
  have hm := hE.1.preimage hn.measurable
  have hp := (hn.measure_preimage hE.1.nullMeasurableSet).trans hE.2.1
  have hF := hE.1.inter hm
  refine ⟨⟨hF, (mem_ae_iff_prob_eq_one hF).1 (Filter.inter_mem
    ((mem_ae_iff_prob_eq_one hE.1).2 hE.2.1) ((mem_ae_iff_prob_eq_one hm).2 hp)),
    Set.inter_subset_left.trans hE.2.2.1, fun j hj => hE.2.2.2 j hj.1⟩, ?_⟩
  intro j
  change (ShellField.negateSequence j ∈ E ∧
    ShellField.negateSequence (ShellField.negateSequence j) ∈ E) ↔
      (j ∈ E ∧ ShellField.negateSequence j ∈ E)
  have hnj : ShellField.negateSequence (ShellField.negateSequence j) = j := by
    funext n
    apply ShellField.ext
    intro x
    simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]
  rw [hnj, and_comm]

/-- Proposition 2.5(ii) fixes the exponent before the smallness threshold,
shell law, or sample. The closed-cube and operator events are those of
`sections/07-exits.tex:330–339,562,573–587`. The simultaneous cell event of
`sections/10-currents.tex:156–164` serves each positive cube scale. -/
theorem currents_rate_events_cond (h_rate : Interfaces.Bilinear.rateIIStmt)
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
              isCurrentsCellEvent hg M (cells M) := by
  obtain ⟨kappa, hk⟩ := h_rate d cstar hd hcstar
  obtain ⟨gc, hgc, hccap, hclosed⟩ := Closed.closedCubeStmt_holds d cstar hd hcstar kappa hk
  obtain ⟨go, hgo, _, hop⟩ := Smoothrate.operatorRateEventStmt_holds d hd cstar hcstar kappa hk
  obtain ⟨gb, hgb, _, hcell⟩ := Cellprob.cellprob_cellEvent d hd cstar hcstar
  let g := min gc (min go gb)
  have hc : g ≤ gc := min_le_left _ _
  have ho : g ≤ go := (min_le_right _ _).trans (min_le_left _ _)
  have hb : g ≤ gb := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨kappa, hk, g, lt_min hgc (lt_min hgo hgb), hc.trans hccap, ?_⟩
  intro gamma hpos hsmall P hP hg
  obtain ⟨E, hE⟩ := (hclosed gamma hpos (hsmall.trans hc)).1 P hP
  let Acc := E ∩ ShellField.negateSequence ⁻¹' E
  obtain ⟨hAcc, hsign⟩ := current_closed_event_both_signs hd hg hP hE
  obtain ⟨Aop, hAop⟩ := hop gamma hg (hsmall.trans ho) P hP Acc hAcc
  obtain ⟨B, hBm, hB1, hB⟩ := hcell gamma hpos (hsmall.trans hb) P hP
  let val : OmegaReg d gamma → ShellSequence d := Subtype.val
  have hval : MeasurableEmbedding val :=
    MeasurableEmbedding.subtype_coe (Provider.omegaReg_properties P hP).1
  let cells : ℕ+ → Set (ShellSequence d) := fun _ => val '' B
  refine ⟨Acc, Aop, cells, hAcc, hsign, hAop, fun M => ⟨hval.measurableSet_image' hBm, ?_, ?_⟩⟩
  · rw [← hval.comap_apply P.toMeasure B]
    exact hB1
  · intro j hj
    obtain ⟨s, hs, he⟩ := hj
    have hsj : s = j := Subtype.ext he
    subst s
    obtain ⟨hfin, hlim, hgrowth, hcost, _⟩ := hB j hs M.val
    exact ⟨hfin, hlim, hgrowth, hcost⟩

end SpontaneousStochasticity.CurrentOperatorLimit
