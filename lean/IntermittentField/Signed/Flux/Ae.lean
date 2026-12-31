module

public import IntermittentField.Signed.Flux.IsPairing
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
import IntermittentField.Signed.Conv.Main
import IntermittentField.Inviscid.Balance.Event.Prob
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar

/-!
# Almost surely, `j_a` is the flux `ivbalFlux`

`sections/07-inviscid.tex:186-198`. For `γ ≤ γ_A`, `σ₀ = σ̄_0(0)`, almost surely `ω ∈ Ω₂` (`ivbalEvent_ae`) and, by
`sgconv_ae` at `s₀ = 3γ/4 > γ/2`, `L^{ν_n} → L⁰` in `H^{-s₀}`; so `sgflux_isSobolevPairing` applies to every
admissible field at once (`sgflux_ae`). Also, a limit `σ₀` of `σ̄_0(ν)` is positive (`sgflux_sigma_pos`).
-/

public section

open MeasureTheory Homogenization Filter Topology SpontaneousStochasticity MatrixChaos
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

/-- **A limit of `σ̄_0(ν)` is positive** (07:185, `ivbridge_sigmaBar_bounds` / `existsUnique_tendsto_sigmaBar`):
for `γ ≤ γ_A`, any `σ₀` with `σ̄_0(ν) → σ₀` as `ν ↓ 0` is positive. -/
theorem sgflux_sigma_pos (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ σ₀ : ℝ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀) → 0 < σ₀ := by
  obtain ⟨γ₀, h₀, hsig⟩ := existsUnique_tendsto_sigmaBar d hd cstar hcstar
  refine ⟨γ₀, h₀, fun γ hγ hle M hM hrot σ₀ hσ ↦ ?_⟩
  obtain ⟨s, hs⟩ := (hsig γ hγ hle M hM hrot 0).exists
  have : (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}).NeBot := ivlim_neBot
  have := tendsto_nhds_unique hσ hs.2
  exact this ▸ hs.1

/-- **`j_a` is the flux `ivbalFlux`, almost surely** (07:186-198): for `γ ≤ γ_A` and `σ₀ = σ̄_0(0)`, almost surely
`ω ∈ Ω₂` and, for every `a` and every admissible `ψ`, the pairing of `L⁰ = ⟨𝟙_D J⁰_0, ·⟩` with `g a ψ` (column `a`
equal to `𝐤_0ᵗψ`, `sgfluxG`) at `s₀ = 3γ/4` exists and equals `ivbalFlux γ σ₀ ω e_a ψ`. -/
theorem sgflux_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ σ₀ : {v : ℝ // 0 < v}, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1) →
      ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbalEvent M σ₀ ∧ ∀ (a : Fin d) (ψ : EuclideanSpace ℝ (Fin d) → Vec d),
        ivbalAdmissible γ (sgfluxVec ψ) →
        IsSobolevPairing (3 / 4 * γ) (fun Φ ↦ signedGradientPairing ω (testMatrix Φ)) (sgfluxG ω a ψ)
          (ivbalFlux γ σ₀ ω (Pi.single a 1) (sgfluxVec ψ)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hB⟩ := ivbalEvent_ae d hd cstar hcstar.1
  obtain ⟨γ₂, h₂, hconv⟩ := sgconv_ae d hd cstar hcstar
  obtain ⟨γ₃, h₃, hsig⟩ := existsUnique_tendsto_sigmaBar d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ (1 / 32)), lt_min (lt_min h₁ h₂) (lt_min h₃ (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), fun γ hγ hle M hM hrot σ₀ hσ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hle
  choose s hs using fun m ↦ (hsig γ hγ l3 M hM hrot m).exists
  have : (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}).NeBot := ivlim_neBot
  have hσ0 : σ₀.1 = s 0 := tendsto_nhds_unique hσ (hs 0).2
  have h1 := hB γ hγ l1 M hM hrot s (fun m ↦ (hs m).2) σ₀ hσ0
  have h2 := hconv γ hγ l2 M hM hrot σ₀ hσ
  filter_upwards [h1, h2] with ω hω hc
  obtain rfl : M.gamma = γ := hM.1
  refine ⟨hω, fun a ψ hψ ↦ ?_⟩
  obtain ⟨hfin, hlim⟩ := hc (3 / 4 * M.gamma) (by linarith)
  exact sgflux_isSobolevPairing M ⟨hγ, l4⟩ σ₀ hω hfin hlim a hψ

end IntermittentField
