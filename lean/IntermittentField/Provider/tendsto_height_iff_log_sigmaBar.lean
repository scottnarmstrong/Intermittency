module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Frozen.abs_log_sigmaBar_div_sub_height_le
import IntermittentField.Ceiling.Basic.Tendsto

/-! Proof of the theorem `IntermittentField.tendsto_height_iff_log_sigmaBar`
(`sections/01-statements.tex:403-405`, Remark 3.14 (i)). By Lemma 2.4(3)
(`abs_log_sigmaBar_div_sub_height_le`), once `γ N ≤ γ₀`,
`|log (σ̄_m / σ̄_n) - H_m(n)| ≤ C √γ |log γ| + 2 γ log 3 → 0`. -/

public section

open Filter Topology
open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField.Provider

theorem tendsto_height_iff_log_sigmaBar (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (lam : ℝ) :
    Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam) ↔
      Tendsto (fun N ↦ Real.log (sigmaBar (M N) (m N) / sigmaBar (M N) (n N))) atTop (𝓝 lam) := by
  obtain ⟨γ₀, C, hγ₀, h⟩ := IntermittentField.abs_log_sigmaBar_div_sub_height_le d hd cstar hcstar
  have hb : Tendsto (fun N ↦ C * (Real.sqrt (γ N) * |Real.log (γ N)|) + 2 * γ N * Real.log 3)
      atTop (𝓝 0) := by
    have h1 := (IntermittentField.tendsto_sqrt_mul_abs_log hγ hγ0).const_mul C
    have h2 := (hγ0.const_mul 2).mul_const (Real.log 3)
    simpa using h1.add h2
  refine IntermittentField.tendsto_iff_of_abs_sub_le hb ?_ lam
  filter_upwards [hγ0.eventually (Iio_mem_nhds hγ₀) |>.mono fun N hN ↦ hN.le] with N hN
  rw [abs_sub_comm]
  simpa only [mul_assoc] using h (γ N) (hγ N) hN (M N) (hM N) (hRot N) (n N) (m N) (hn N)

end IntermittentField.Provider
