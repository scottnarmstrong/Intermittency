module

public import IntermittentField.Inviscid.Balance.Flux.Path
public import IntermittentField.Frozen.existsUnique_isInviscidLimit
import IntermittentField.Inviscid.Balance.Event.Prob

/-!
# The first limit of the local energy balance, almost surely (Lemma 7.3, (e.inv.balance))

`sections/07-inviscid.tex:200-215`. `ivbal_limit_path` holds on `Ω₂` once the inviscid limit exists and is
unique; both hold almost surely (`ivbalEvent_ae`, `existsUnique_isInviscidLimit`), so almost surely, for every
slope `ξ` and every `χ ∈ C^∞_c(D)`, `∫_D χ ν_n |∇u^{ν_n}_0[ξ]|² → 𝓘_ξ(χ)` (`ivbal_limit_ae`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

/-- **(e.inv.balance), first limit, almost surely** (07:200-215): there is `γ_A` such that for `γ ≤ γ_A`, every
rotation-invariant shell model and `σ₀ = σ̄_0(0)`, almost surely, for every `ξ` and every `χ ∈ C^∞_c(□_0)`,
`∫_D χ ν_n |∇u^{ν_n}_0[ξ]|² → 𝓘_ξ(χ)` along `ν_n = 2^{-n} σ₀`. -/
theorem ivbal_limit_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m))) →
      ∀ σ₀ : {v : ℝ // 0 < v}, σ₀.1 = s₀ 0 → ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (χ : Vec d → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ cube (0 : Vec d) 0 →
        Tendsto (fun n ↦ ∫ x in cube (0 : Vec d) 0,
          χ x * (ivbalNu σ₀ n).1 * vecNormSq (ivbalGrad (ivbalNu σ₀ n) ω ξ x)) atTop
          (𝓝 (ivbalI M.gamma σ₀ ω ξ χ)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hE⟩ := ivbalEvent_ae d hd cstar hcstar.1
  obtain ⟨γ₂, h₂, hU⟩ := existsUnique_isInviscidLimit d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (1 / 32), lt_min (lt_min h₁ h₂) (by norm_num), fun γ hγ hle M hM hrot s₀ hs σ₀ hσ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨l1, l2⟩, l3⟩ := hle
  have hMγ : M.gamma = γ := hM.1
  have hσt : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1) := by rw [hσ]; exact hs 0
  filter_upwards [hE γ hγ l1 M hM hrot s₀ hs σ₀ hσ, hU γ hγ l2 M hM hrot] with ω hω hu ξ χ hχ hc hsup
  exact ivbal_limit_path M ⟨by rw [hMγ]; exact hγ, by rw [hMγ]; exact l3⟩ σ₀ hω hσt (hu 0 ξ) hχ hc hsup

end IntermittentField
