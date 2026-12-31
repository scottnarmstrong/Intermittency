module

public import IntermittentField.Inviscid.Scaling.Viscosity

/-!
# The scaled ratio `η` with the produced limit `σ̄ₘ(0)` ((10.3)–(10.4))

`η_m(ν) = ν / σ̄_m(0)`, with `σ̄_m(0)` the limit of `σ̄_m(ν)` as `ν ↓ 0`, which exists and is positive for `γ ≤ γ_A`
(`ivbridge_sigmaBar_bounds`). The limit family is produced, not assumed: `η_{m+k}(ν) = η_m(3^{-γ k} ν)`.
-/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling Filter
open scoped Topology

namespace IntermittentField

/-- (e.inv.scaling), second half: for `γ ≤ γ_A` there is a family `σ̄_m(0) = s₀ m > 0` of limits of `σ̄_m(ν)` as
`ν ↓ 0`, with `s₀ m = 3^{γ m} s₀ 0` and `ν / s₀ (m + k) = 3^{-γ k} ν / s₀ m`. -/
theorem ivscale_eta_exists (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∃ s₀ : ℤ → ℝ, (∀ m : ℤ, 0 < s₀ m ∧
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m)) ∧ s₀ m = (3 : ℝ) ^ (γ * (m : ℝ)) * s₀ 0) ∧
      ∀ (m k : ℤ) (ν : {v : ℝ // 0 < v}), ν.1 / s₀ (m + k) = (ivscale_viscosity γ k ν).1 / s₀ m := by
  obtain ⟨γA, hγA, H⟩ := ivbridge_sigmaBar_bounds d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle M hM ↦ ?_⟩
  obtain ⟨s₀, hs₀, -⟩ := H γ hγ hle M hM
  exact ⟨s₀, hs₀, ivscale_eta M hM hc s₀ fun l ↦ (hs₀ l).2.1⟩

end IntermittentField
