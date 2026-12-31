module

public import SpontaneousStochasticity.Markov.Kernel
import SpontaneousStochasticity.Markov.EndpointDuality
import SpontaneousStochasticity.Markov.LaplaceLimit
import SpontaneousStochasticity.Markov.LaplacePairing

/-! # Reversal duality, Lebesgue invariance and adjoint L² contractions -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov
open scoped BoundedContinuousFunction NNReal Topology

/-- Duality for the two signs on the common selection event. Hypotheses: the statements l.selection
and e.selection.identification. -/
theorem selectionDualityStmt_cond (h_select : selectionLemmaStmt)
    (h_identification : selectionIdentificationStmt) : selectionDualityStmt := by
  intro d hd gamma hg P cc hcc c hc _ A hA k _ j hj L R hL hR
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  let j' := Gauge.negateOmegaReg j
  obtain ⟨hkillL, htightL⟩ := selected_event_premises hd hg P cc hcc c hc A hA k j hj false
  obtain ⟨hkillR, htightR⟩ := selected_event_premises hd hg P cc hcc c hc A hA k j hj true
  have hmoveL := selected_from_moving_cond h_select hd hg hkillL htightL hL
  have hmoveR := selected_from_moving_cond h_select hd hg hkillR htightR hR
  have hIdL := h_identification hd hg j hkillL htightL L hL
  have hIdR := h_identification hd hg j' hkillR htightR R hR
  have hjL : j.1 ∈ cc := (signed_mem_selection_events hj false).1.1
  have hjR : j'.1 ∈ cc := (signed_mem_selection_events hj true).1.1
  obtain ⟨K, hK⟩ := selectedStrongMarkov hd hg hL hmoveL htightL
  obtain ⟨J, hJ⟩ := selectedStrongMarkov hd hg hR hmoveR htightR
  apply selected_duality_of_compact_pairing L R K J hK hJ
  intro t f g hf hg₀
  exact markov_compact_pairing_of_laplace L R hK.1 hJ.1 f g hf hg₀ (fun n =>
    markov_selected_laplace_pairing hd hg hcc j hjL hjR L R hIdL hIdR f g hf hg₀
      ⟨n.val, Nat.cast_pos.mpr n.pos⟩) t

end SpontaneousStochasticity.Markov
