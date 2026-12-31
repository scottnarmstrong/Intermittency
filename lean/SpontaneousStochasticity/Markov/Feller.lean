module

public import SpontaneousStochasticity.Markov.Kernel
import SpontaneousStochasticity.Markov.Decay
import SpontaneousStochasticity.Markov.FellerContinuity

/-! # The common-event Feller and strong Markov properties -/

public section

namespace SpontaneousStochasticity.Markov

open Homogenization MarkovProcess Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov

/-- On the common selection event the selected paths form a conservative,
strong Markov family with a C₀ Feller semigroup. Hypothesis: the statement of `l.selection`. -/
theorem selectionFellerStmt_cond (h_select : selectionLemmaStmt) : selectionFellerStmt := by
  intro d hd gamma hg P cc hcc c hc hc1 A hA k hk j hj neg sample L hL
  obtain ⟨hkill, htight⟩ := selected_event_premises hd hg P cc hcc c hc A hA k j hj neg
  have hmove := selected_from_moving_cond h_select hd hg hkill htight hL
  have hcont := continuous_selected_of_moving hd hg hL hmove
  obtain ⟨K, hK⟩ := selectedStrongMarkov hd hg hL hmove htight
  have hex : j.1 ∈ omegaEx k A := (signed_mem_selection_events hj false).2
  exact ⟨K, hK, selected_feller_of_uniform_decay L hcont K hK.2.2.2.1
    (selected_uniform_decay hd hg P c hc hc1 A hA k hk j hex neg L hL)⟩

end SpontaneousStochasticity.Markov
