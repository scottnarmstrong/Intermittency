module

public import IntermittentField.Signed.Rep.Conv
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
import IntermittentField.Frozen.inviscid_selection
import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar

/-!
# Almost sure convergence of `⟨Φ, 𝟙_D J^μ_0⟩` on every test

`sections/07-inviscid.tex:170-172`. By `inviscid_selection`, almost surely `u⁰_0[e_k]` is the inviscid limit
(`IsInviscidLimit`) for every `k`; then `sgrep_tendsto` gives, on that event, `⟨Φ, 𝟙_D J^μ_0⟩ → ⟨𝟙_D J⁰_0, Φ⟩`
as `μ ↓ 0` simultaneously for all matrix test functions `Φ`.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

/-- **`L^μ Φ → L⁰ Φ` a.s. for every test `Φ`** (07:170-172): for `γ ≤ γ_A` and a rotation-invariant shell
model, almost surely, for every matrix test function `Φ`, `⟨Φ, 𝟙_D J^μ_0⟩ → ⟨𝟙_D J⁰_0, Φ⟩` as `μ ↓ 0`
(`signedGradientPairing`, the pairing of the limit field). -/
theorem sgrep_ae_tendsto (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ Φ : Fin d → Fin d → TestFunction
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
        Tendsto (fun μ : {v : ℝ // 0 < v} ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix μ.2 0 ω) (WithLp.ofLp x)))
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (signedGradientPairing ω (MatrixChaos.testMatrix Φ))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, hsel⟩ := inviscid_selection d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, hsig⟩ := existsUnique_tendsto_sigmaBar d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨α, κ₀, κ', C, -, -, -, hM'⟩ := hsel γ hγ (hle.trans (min_le_left _ _))
  have hs : ∀ m : ℤ, ∃ s : ℝ, 0 < s ∧ Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 s) :=
    fun m ↦ (hsig γ hγ (hle.trans (min_le_right _ _)) M hM hrot m).exists
  choose s₀ _ hs₀ using hs
  have hae := (hM' M hM hrot s₀ hs₀).2.2.1
  filter_upwards [hae] with ω hω Φ
  exact sgrep_tendsto ω (fun k ↦ (hω 0 (Pi.single k 1)).1) Φ

end IntermittentField
