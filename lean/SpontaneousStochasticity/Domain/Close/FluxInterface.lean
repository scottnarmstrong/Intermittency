module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Interfaces.Closed
public import SpontaneousStochasticity.Interfaces.Domain
public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.Domain.Close.Event
import SpontaneousStochasticity.Domain.Close.FluxLocality
import SpontaneousStochasticity.Domain.LocalSubcritical

/-! # The domain flux locality interface on the common event -/

public section

namespace SpontaneousStochasticity.Domain

open Homogenization Interfaces.Closed Interfaces.Domain Interfaces.Killedgraph
open Interfaces.Oplimit MeasureTheory TopologicalSpace
open scoped Distributions

/-- Step 2 applied to cutoffs already bundled on the generator domain. -/
theorem domain_subcritical_test_cutoff {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    {Acc : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc) (hAccSign : SignInvariant Acc)
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L) (j : A) (hj : j.1 ∈ Acc)
    (cells : ℕ+ → Set (ShellSequence d))
    (hc : ∀ M, isCurrentsCellEvent hg M (cells M)) (hjc : ∀ M, j.1 ∈ cells M)
    {G : Opens (Vec d)} (hG : isScalarGeneratorDomainSet G)
    (f u : ScalarL2 (G : Set (Vec d))) (hu : isKilledGraphResolvent (L j) G 1 f u)
    (θ : ℝ) (hθ : gamma / 2 < θ) (ζ : 𝓓(G, ℝ)) :
    ∃ C, hasDomainGradientSobolevNormLE (-θ) (fun x => ζ x * u x) C := by
  let ζ₀ : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
    ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, Set.subset_univ _⟩
  have hs : 1 - θ < 1 - gamma / 2 := sub_lt_sub_left hθ 1
  obtain ⟨C, _, hC⟩ :=
    domain_subcritical_local hd hg P hAcc hAccSign A hAreg L hL j hj cells hc hjc (1 - θ) hs ζ₀
  refine ⟨C * ‖f‖, ?_⟩
  have H := hC G hG ζ.tsupport_subset f u hu
  rw [show 1 - θ - 1 = -θ by ring] at H
  exact H

/-- The statement of `p.domain` (flux locality), using `p.rate`(ii) and `p.selection` only for the
common current event. -/
theorem domainFluxLocalityStmt_cond
    (h_rate : Interfaces.Bilinear.rateIIStmt)
    (h_selection : Interfaces.Event.selectionPropStmt) :
    domainFluxLocalityStmt := by
  intro d hd cstar hcstar
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨g, hev⟩ := domain_common_event_cond h_rate h_selection d hd cstar hcstar
  refine ⟨g, ?_⟩
  intro gamma hg0 P hP
  dsimp only
  intro A hAreg L hL
  let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg0.1, hg0.2.trans g.2.2⟩
  obtain ⟨B, Acc, cells, hBA, hsign, hm, hp, hAcc, hAccSign, hBAcc, hc⟩ := hev gamma hg0 P hP A hAreg L hL
  refine ⟨B, hBA, hsign, hm, hp, ?_⟩
  intro j hj G hG f u hu θ hθ₁ hθ₂
  let k : A := ⟨j, hBA hj⟩
  exact domain_flux_locality_of_subcritical hg ⟨j, hAreg k.2⟩ hθ₁ hθ₂ u
    (domain_subcritical_test_cutoff hd hg P hAcc hAccSign A hAreg L hL k (hBAcc hj)
      cells (fun M => (hc M).1) (fun M => (hc M).2 hj) hG f u hu θ hθ₁)

/-- The existence and uniqueness clause of `p.domain` (flux locality). -/
theorem localizedDomainFluxExistsUniqueStmt_cond
    (h_rate : Interfaces.Bilinear.rateIIStmt)
    (h_selection : Interfaces.Event.selectionPropStmt) :
    localizedDomainFluxExistsUniqueStmt := by
  intro d hd cstar hcstar
  obtain ⟨g, hflux⟩ := domainFluxLocalityStmt_cond h_rate h_selection d hd cstar hcstar
  refine ⟨g, ?_⟩
  intro gamma hg P hP
  dsimp only
  intro A hAreg L hL
  obtain ⟨B, hBA, hs, hm, hB, hlocal⟩ := hflux gamma hg P hP A hAreg L hL
  exact ⟨B, hBA, hs, hm, hB, fun j hj G hG f u hu θ hθ₁ hθ₂ =>
    (hlocal j hj G hG f u hu θ hθ₁ hθ₂).2⟩

end SpontaneousStochasticity.Domain
