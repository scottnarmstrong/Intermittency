module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Equipartition.Scales

/-!
# The gain of effective diffusivity along a sequence

`sections/11-law.tex:77`: "By the third relation in (e.height.id), `σ̄_m/σ̄_n → e^λ`", for a
sequence of models with `γ → 0`, `m − n → ∞` and `H_m(n) → λ`.
-/

public section

open Filter Topology Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency.PathLaw

/-- `σ̄_m/σ̄_n → e^λ` along a sequence of models with `γ → 0`, `m − n → ∞` and `H_m(n) → λ`
(`11-law.tex:77`): `equi_sigmaBar_ratio_tendsto` on a tail of the sequence. -/
theorem llmix_tendsto_sigmaBar_div (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop) (lam : ℝ)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    Tendsto (fun N ↦ sigmaBar (M N) (m N) / sigmaBar (M N) (n N)) atTop (𝓝 (Real.exp lam)) := by
  obtain ⟨N₀, h⟩ := eventually_atTop.1 (hmn.eventually_ge_atTop 2)
  refine (tendsto_add_atTop_iff_nat N₀).1 ?_
  exact equi_sigmaBar_ratio_tendsto hd hcstar (fun N ↦ hγ (N + N₀))
    ((tendsto_add_atTop_iff_nat N₀).2 hγ0) (fun N ↦ hM (N + N₀)) (fun N ↦ hRot (N + N₀))
    (fun N ↦ by have := h (N + N₀) (Nat.le_add_left _ _); omega)
    ((tendsto_add_atTop_iff_nat N₀).2 hlim)

end LagrangianIntermittency.PathLaw
