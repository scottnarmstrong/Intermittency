module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Interfaces.Domain
public import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Domain.Close.CommutatorLimit
import SpontaneousStochasticity.Domain.Close.EndpointZero
import SpontaneousStochasticity.Domain.Close.Event
import SpontaneousStochasticity.Domain.Close.Rigidity
import SpontaneousStochasticity.Domain.Close.SubcriticalInterface
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Endpoint.Logarithmic

/-! # The domain proposition on the common current event -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Homogenization Interfaces.Domain MeasureTheory
open scoped Distributions

/-- Proposition `p.domain`(ii). The hypotheses `p.rate`(ii) and p.selection provide the common
event. Endpoint membership makes the local commutator limits zero, and vanishing of the limits
implies a zero weak gradient. -/
theorem domainIiStmt_cond
    (h_rate : Interfaces.Bilinear.rateIIStmt)
    (h_selection : Interfaces.Event.selectionPropStmt) : domainIiStmt := by
  intro d hd cstar hcstar
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨gamma₀, hev⟩ := domain_common_event_cond h_rate h_selection d hd cstar hcstar
  refine ⟨gamma₀, ?_⟩
  intro gamma hg₀ P hP
  dsimp only
  intro A hAreg L hL
  let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg₀.1, hg₀.2.trans gamma₀.2.2⟩
  obtain ⟨B, Acc, cells, hBA, hsign, hm, hp, hAcc, hAccSign, hBAcc, hc⟩ :=
    hev gamma hg₀ P hP A hAreg L hL
  refine ⟨B, hBA, hsign, hm, hp, fun j hj G hG f u hu U hUG => ?_⟩
  let k : A := ⟨j, hBA hj⟩
  let s : OmegaReg d gamma := ⟨j, hAreg k.2⟩
  let θ := 3 * gamma / 4
  have hθ₁ : gamma / 2 < θ := by dsimp only [θ]; linarith only [hg.1]
  have hθ₂ : θ < gamma := by dsimp only [θ]; linarith only [hg.1]
  refine ⟨?_, ?_⟩
  · intro hmem χ _ η hχη J hJ
    let χG : 𝓓(G, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset.trans hUG⟩
    obtain ⟨ζ, hηζ⟩ := domain_exists_supported_cutoff G η.hasCompactSupport.isCompact η.tsupport_subset
    obtain ⟨a, _, hlim⟩ := domain_commutator_tendsto_defect hd hg P hAcc hAccSign A hAreg L hL
      k (hBAcc hj) cells (fun M => (hc M).1) (fun M => (hc M).2 hj) hG f u hu
      θ hθ₁ hθ₂ χG η ζ hχη hηζ J hJ
    have hzero := domain_endpoint_commutator_zero hg s hUG (⇑u)
      (fun ξ => Endpoint.MemLocalSobolev.exists_cutoff_memLogarithmicEndpoint hmem ξ) χ η hχη J hJ _ hlim
    rwa [hzero] at hlim
  · exact domain_zero_gradient_of_commutators hd hg P hAcc hAccSign A hAreg L hL k (hBAcc hj)
      cells (fun M => (hc M).1) (fun M => (hc M).2 hj) hG f u hu hUG

/-- Both clauses of Proposition p.domain with their common-event inputs
`p.rate`(ii) and p.selection. -/
theorem domain_proposition_cond
    (h_rate : Interfaces.Bilinear.rateIIStmt)
    (h_selection : Interfaces.Event.selectionPropStmt) :
    domainIStmt ∧ domainIiStmt :=
  ⟨domainIStmt_cond h_rate h_selection, domainIiStmt_cond h_rate h_selection⟩

end SpontaneousStochasticity.Domain
