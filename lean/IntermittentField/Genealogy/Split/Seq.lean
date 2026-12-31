module

public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.meanFactor
public import IntermittentField.Frozen.Defs.cubeMatrix
import IntermittentField.Frozen.block_mean_startup

/-! # Sequences of models: `b_s → 1` (`06:4`, `06:92`)

Along a sequence of models with `γ N → 0` the mean factors `b_{s N} = meanFactor (M N) (s N)` tend to `1`, for any scales `s N`
(Theorem 4.3(7): `|b_s - 1| ≤ C √γ`). -/

public section

open Filter Topology AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

/-- `b_{s N} → 1` for any scales `s N`, along a sequence of shell models with `γ N → 0`. -/
theorem gnsplit_meanFactor_tendsto (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∀ (γ : ℕ → ℝ), (∀ N, 0 < γ N) → Tendsto γ atTop (𝓝 0) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) → (∀ N, IsRotationInvariant (M N)) →
    ∀ s : ℕ → ℤ, Tendsto (fun N ↦ meanFactor (M N) (s N)) atTop (𝓝 1) := by
  obtain ⟨J₁, h⟩ := block_mean_startup d hd cstar hcstar κ hκ
  refine ⟨J₁, fun J j₀ j₁ hJ₁ hJ hj₀ hj₁ γ hγ hγ0 M hM hRot s ↦ ?_⟩
  obtain ⟨C, γ₀, hγ₀, h'⟩ := h J j₀ j₁ hJ₁ hJ hj₀ hj₁
  have hsmall : Tendsto (fun N ↦ C * Real.sqrt (γ N)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero |>.comp hγ0).const_mul C
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ hsmall)
  filter_upwards [(tendsto_order.1 hγ0).2 γ₀ hγ₀] with N hN
  have := (h' (γ N) (hγ N) hN.le (M N) (hM N) (hRot N) (s N) 0 (s N - 2) le_rfl).2.1
  simpa [Real.norm_eq_abs] using this

end IntermittentField
