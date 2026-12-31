module

public import SpontaneousStochasticity.Markov.CompactUniform
import SpontaneousStochasticity.SelectionGrid.CubeLimits
import SpontaneousStochasticity.Tight.CompactModulus
import SpontaneousStochasticity.Reversal.SelectedComparison

/-! # Moving-start convergence on the common selection event -/

public section

namespace SpontaneousStochasticity.Markov

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Homogenization MeasureTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov Interfaces.Tight

/-- At scale zero the symmetry hull supplies membership in each of the
three events for either sign of the sample. -/
theorem signed_mem_selection_events {d : ℕ} {gamma : ℝ} {cc tight ex : Set (ShellSequence d)}
    {j : OmegaReg d gamma} (hj : j.1 ∈ omegaSel gamma cc tight ex) (neg : Bool) :
    (if neg then Gauge.negateOmegaReg j else j).1 ∈ cc ∩ tight ∩ ex := by
  simp only [omegaSel, selectionSymmetryHull, mem_iInter, mem_preimage] at hj
  cases neg
  · simpa only [Bool.false_eq_true, ite_false, Shell.dilate_zero] using hj 0 false
  · simpa only [ite_true, Shell.dilate_zero, Gauge.negateOmegaReg] using hj 0 true

/-- Pointwise prerequisites of the selection lemma, from the common event. -/
theorem selected_event_premises {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Interfaces.Closed.isClosedCubeEvent hd hg P cc →
    ∀ c : ℝ, 0 < c → ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ (k : {m : ℤ // m ≠ 0} → ℕ) (j : OmegaReg d gamma),
      j.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) →
      ∀ neg : Bool, let sample := if neg then Gauge.negateOmegaReg j else j
      killedResolventsConverge hd hg sample ∧ viscousTightFromCompacts hd hg sample := by
  intro hcc c hc A hA k j hj neg sample
  have hp := signed_mem_selection_events hj false
  have hs := signed_mem_selection_events hj neg
  exact ⟨SelectionGrid.gridKilledResolventsConverge hd hg hcc sample hs.1.1,
    Tight.tightness_on_omega_tight hd hg P cc hcc c hc A hA j hp.1.2 neg⟩

/-- The selected law at each fixed start agrees with the family obtained
from `l.selection` and consequently also has its moving-start limit. -/
theorem selected_from_moving_cond (h_select : selectionLemmaStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {j : OmegaReg d gamma} {L : Vec d → PathLaw d}
    (hkill : killedResolventsConverge hd hg j) (htight : viscousTightFromCompacts hd hg j)
    (hL : isSelectedPathLaw hd hg j L) : selectedFromMovingStarts hd hg j L := by
  obtain ⟨V, hV, hmove, _⟩ := h_select hd hg j hkill htight
  rw [Reversal.reversal_selectedLaw_eq hd hg hL hV]
  exact hmove

/-- The compact-uniform conclusion of sections/08-limit.tex:91–98.
Hypothesis: the statement of `l.selection`. -/
theorem selectionCompactUniformStmt_cond (h_select : selectionLemmaStmt) :
    selectionCompactUniformStmt := by
  intro d hd gamma hg P cc hcc c hc _ A hA k _ j hj neg sample L hL
  obtain ⟨hkill, htight⟩ := selected_event_premises hd hg P cc hcc c hc A hA k j hj neg
  have hmove := selected_from_moving_cond h_select hd hg hkill htight hL
  exact ⟨selectedPathLaw_starts hd hg hL, continuous_selected_of_moving hd hg hL hmove,
    compactUniform_selected_of_moving hd hg hL hmove⟩

end SpontaneousStochasticity.Markov
