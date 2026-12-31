module

public import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar
public import IntermittentField.Frozen.existsUnique_isInviscidLimit
public import IntermittentField.Frozen.inviscidSolution_scaling
public import IntermittentField.Inviscid.Balance.Event.Prob

/-!
# The almost sure event of the critical exponent argument

`sections/07-inviscid.tex:206-217, 244-246`. For `γ ≤ γA`, almost surely `ω ∈ Ω₂` with `σ₀ = σ̄_0(0)`
(`ivbalEvent_ae`), the inviscid limit exists and is unique for all `ξ` (`existsUnique_isInviscidLimit`), and
the same holds for every dilated environment `T_m ω`, because `T_m` preserves `ℙ`
(`inviscidSolution_scaling`).
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

/-- **The event of the critical exponent argument**: `σ₀ = σ̄_0(0)`, and almost surely for every `m` the
dilated environment `T_m ω` is in `Ω₂` and has a unique inviscid limit for every `ξ`. -/
theorem ivsob_event_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ σ₀ : {v : ℝ // 0 < v},
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ m : ℤ,
          SpontaneousStochasticity.Shell.dilate γ m ω ∈ ivbalEvent M σ₀ ∧
          ∀ ξ : Vec d, ∃! u, IsInviscidLimit 0 ξ (SpontaneousStochasticity.Shell.dilate γ m ω) u := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hB⟩ := ivbalEvent_ae d hd cstar hcstar.1
  obtain ⟨γ₂, h₂, hU⟩ := existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨γ₃, h₃, hS⟩ := inviscidSolution_scaling d hd cstar hcstar
  obtain ⟨γ₄, h₄, hσ⟩ := existsUnique_tendsto_sigmaBar d hd cstar hcstar
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ γ₄)) (1 / 32), lt_min (lt_min (lt_min h₁ h₂) (lt_min h₃ h₄))
    (by norm_num), min_le_right _ _, fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, -⟩ := hle
  choose s hs using fun m ↦ (hσ γ hγ l4 M hM hrot m).exists
  obtain ⟨hT, -⟩ := hS γ hγ l3 M hM hrot
  refine ⟨⟨s 0, (hs 0).1⟩, (hs 0).2, ?_⟩
  have h1 := hB γ hγ l1 M hM hrot s (fun m ↦ (hs m).2) ⟨s 0, (hs 0).1⟩ rfl
  have h2 := hU γ hγ l2 M hM hrot
  refine ae_all_iff.2 fun m ↦ ?_
  have := (hT m).quasiMeasurePreserving.ae (h1.and h2)
  filter_upwards [this] with ω hω
  exact ⟨hω.1, fun ξ ↦ hω.2 0 ξ⟩

end IntermittentField
