module

public import IntermittentField.Inviscid.MeasureProps.Pos.Extend
import IntermittentField.Inviscid.MeasureProps.Props.Psd
import IntermittentField.Inviscid.Balance.Lp.Ae

/-!
# The interior identity for an arbitrary energy measure (Step 1 of Theorem 3.1(d), 07:252-256)

For `γ ≤ γ_A`, every rotation invariant shell model and every energy measure `μ` (`IsEnergyMeasure M 0 μ`),
almost surely: `μ_ω(E)` is positive semidefinite for every Borel `E`, and
`ξ · (∫ χ dμ_ω) ξ = σ₀⁻¹ 𝓘_ξ(χ)` for every `ξ` and every `χ ∈ C_c^∞(D)` (`ivpos_identity`).
It holds for a countable dense family by `ivpos_ae_fixed` and for all `χ` by `ivpos_extend`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

/-- **The interior identity**: almost surely, for all `ξ` and `χ ∈ C_c^∞(D)`,
`ξ · (∫ χ dμ) ξ = σ₀⁻¹ 𝓘_ξ(χ)`, and `μ(E)` is positive semidefinite for all Borel `E`. -/
theorem ivpos_identity (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m))) →
      ∀ σ₀ : {v : ℝ // 0 < v}, σ₀.1 = s₀ 0 →
      ∀ᵐ ω ∂M.P.toMeasure, (∀ E, MeasurableSet E → (μ ω E).PosSemidef) ∧
        ∀ χ : Vec d → ℝ, IvposTest χ → ∀ ξ : Vec d,
          vecDot ξ (matVecMul (∫ᵛ x, χ x ∂•μ ω) ξ) = σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hfixed⟩ := ivpos_ae_fixed d hd cstar hcstar
  obtain ⟨γ₂, h₂, hlim⟩ := ivbal_limit_ae d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, fun γ hγ hle M hM hrot μ hμ s₀ hs σ₀ hσ ↦ ?_⟩
  simp only [le_min_iff] at hle
  have hσt : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1) := by rw [hσ]; exact hs 0
  choose F hFc hFt hFd using fun m ↦ ivpos_family (d := d) m
  have hfix : ∀ᵐ ω ∂M.P.toMeasure, ∀ k, ∀ f ∈ F k, ∀ ξ, vecDot ξ (matVecMul (∫ᵛ x, f x ∂•μ ω) ξ) =
      σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ f :=
    ae_all_iff.2 fun k ↦ (ae_ball_iff (hFc k)).2 fun f hf ↦
      hfixed γ hγ hle.1 M hM hrot μ hμ s₀ hs σ₀ hσ f (hFt k f hf).1
  filter_upwards [ivprop_psd M hμ, hlim γ hγ hle.2 M hM hrot s₀ hs σ₀ hσ, hfix] with ω hP hL hF
  exact ⟨hP, ivpos_extend M (ivbalNu σ₀) ω hP (hμ.1 ω) (fun ξ χ ↦ σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ)
    (fun ξ χ hχ ↦ ivpos_q_tendsto M σ₀ hσt (fun ξ' ↦ hL ξ' χ hχ.1 hχ.2.1 hχ.2.2) ξ) F
    (fun k ↦ ⟨hFt k, hFd k⟩) hF⟩

end IntermittentField
