module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Interfaces.Domain
public import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Domain.Close.Event
import SpontaneousStochasticity.Domain.Close.FluxEquation
import SpontaneousStochasticity.Domain.CubeSubcritical
import SpontaneousStochasticity.Domain.LocalSubcritical

/-! # The subcritical part of the domain proposition -/

public section

namespace SpontaneousStochasticity.Domain

open Homogenization Interfaces.Domain MeasureTheory

/-- Proposition `p.domain`(i). The hypotheses `p.rate`(ii) and p.selection provide the common event.
The distributional divergence and both subcritical gradient bounds hold on that event for the
supplied limit family. -/
theorem domainIStmt_cond
    (h_rate : Interfaces.Bilinear.rateIIStmt)
    (h_selection : Interfaces.Event.selectionPropStmt) : domainIStmt := by
  intro d hd cstar hcstar
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨g, hev⟩ := domain_common_event_cond h_rate h_selection d hd cstar hcstar
  refine ⟨g, ?_⟩
  intro gamma hg0 P hP
  dsimp only
  intro A hAreg L hL
  let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg0.1, hg0.2.trans g.2.2⟩
  obtain ⟨B, Acc, cells, hBA, hsign, hm, hp, hAcc, hAccSign, hBAcc, hc⟩ :=
    hev gamma hg0 P hP A hAreg L hL
  refine ⟨B, hBA, hsign, hm, hp, fun j hj => ?_⟩
  let k : A := ⟨j, hBA hj⟩
  refine ⟨?_, ?_, ?_⟩
  · intro G hG f u hu θ hθ₁ hθ₂ φ ζ hφζ
    exact domain_flux_divergence hd hg P hAcc hAccSign A hAreg L hL k (hBAcc hj)
      cells (fun M => (hc M).1) (fun M => (hc M).2 hj) hG f u hu θ hθ₁ hθ₂ φ ζ hφζ
  · exact domain_subcritical_local hd hg P hAcc hAccSign A hAreg L hL k (hBAcc hj)
      cells (fun M => (hc M).1) (fun M => (hc M).2 hj)
  · intro M s hs
    exact domain_subcritical_cube hd hg P hAcc hAccSign A hAreg L hL k (hBAcc hj)
      M (hc M).1 ((hc M).2 hj) s hs

end SpontaneousStochasticity.Domain
