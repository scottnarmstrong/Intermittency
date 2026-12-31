module

public import IntermittentField.Frozen.Defs.height
import IntermittentField.Ceiling.Basic.HeightBounds
import IntermittentField.Ceiling.Basic.Molecular
import IntermittentField.Ceiling.Basic.Tendsto

/-! Proof of the theorem `IntermittentField.tendsto_height_iff_of_molecularRatio`
(`sections/01-statements.tex:403-405`, Remark 3.14 (ii)). `ϱ_{n+2} ≤ ϱ_n → 0`, and
`|H_m(n) - γ (m - n) log 3| ≤ ½ log (1 + ϱ_{n+2}) + 2 γ log 3 → 0` (`abs_height_sub_mul_le`). -/

public section

open Filter Topology
open AnomalousScaling

namespace IntermittentField.Provider

theorem tendsto_height_iff_of_molecularRatio (cstar : ℝ) (hcstar : 0 < cstar)
    (ν γ : ℕ → ℝ) (hν : ∀ N, 0 ≤ ν N) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : Tendsto (fun N ↦ molecularRatio (ν N) (γ N) cstar (n N)) atTop (𝓝 0)) (lam : ℝ) :
    Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam) ↔
      Tendsto (fun N ↦ γ N * (m N - n N) * Real.log 3) atTop (𝓝 lam) := by
  have _ := hν -- a source premise; only `ν²` enters
  have h2 : Tendsto (fun N ↦ molecularRatio (ν N) (γ N) cstar (n N + 2)) atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ IntermittentField.molecularRatio_nonneg _ (hγ N) hcstar _)
      (fun N ↦ IntermittentField.molecularRatio_add_two_le _ (hγ N) hcstar _) hϱ
  have hb : Tendsto (fun N ↦ 1 / 2 * Real.log (1 + molecularRatio (ν N) (γ N) cstar (n N + 2)) +
      2 * γ N * Real.log 3) atTop (𝓝 0) := by
    have h1 := ((h2.const_add 1).log (by norm_num)).const_mul (1 / 2)
    have h3 := (hγ0.const_mul 2).mul_const (Real.log 3)
    simpa using h1.add h3
  exact IntermittentField.tendsto_iff_of_abs_sub_le hb
    (Eventually.of_forall fun N ↦ IntermittentField.abs_height_sub_mul_le _ (hγ N) hcstar (hn N)) lam

end IntermittentField.Provider
