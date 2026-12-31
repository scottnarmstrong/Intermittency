module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.inviscidSolution
import IntermittentField.Frozen.inviscid_selection
import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar

/-!
# Identification of `T_{A_*} e`: the almost sure properties of `u⁰_0`

`sections/01-statements.tex:172-177`. By `inviscid_selection`, almost surely `u⁰_0[ξ]` is the inviscid limit for every
`ξ` and `ξ ↦ u⁰_0[ξ]` is linear: `u⁰_0[ξ] = ∑_k ξ_k u⁰_0[e_k]`.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

/-- **Almost surely `u⁰_0` is the inviscid limit and linear in `ξ`** (`01-statements.tex:172-177`), for `γ ≤ γ_A` and
a rotation-invariant shell model. -/
theorem cnid_selection (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, (∀ ξ : Vec d, IsInviscidLimit 0 ξ ω (inviscidSolution 0 ξ ω)) ∧
        ∀ ξ : Vec d, inviscidSolution 0 ξ ω = ∑ k, ξ k • inviscidSolution 0 (Pi.single k 1) ω := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, hsel⟩ := inviscid_selection d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, hsig⟩ := existsUnique_tendsto_sigmaBar d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨α, κ₀, κ', C, -, -, -, hM'⟩ := hsel γ hγ (hle.trans (min_le_left _ _))
  have hs : ∀ m : ℤ, ∃ s : ℝ, 0 < s ∧ Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 s) :=
    fun m ↦ (hsig γ hγ (hle.trans (min_le_right _ _)) M hM hrot m).exists
  choose s₀ _ hs₀ using hs
  obtain ⟨-, -, hlim, hlin⟩ := hM' M hM hrot s₀ hs₀
  filter_upwards [hlim, hlin] with ω h1 h2
  refine ⟨fun ξ ↦ (h1 0 ξ).1, fun ξ ↦ ?_⟩
  let f : Vec d →ₗ[ℝ] (Vec d → ℝ) := IsLinearMap.mk' (fun ξ ↦ inviscidSolution 0 ξ ω)
    ⟨fun a b ↦ by simpa using h2 0 1 1 a b, fun c a ↦ by simpa using h2 0 c 0 a 0⟩
  have hξ : ξ = ∑ k, ξ k • (Pi.single k 1 : Vec d) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have := congrArg f hξ
  simpa [f, map_sum, map_smul] using this

end IntermittentField
