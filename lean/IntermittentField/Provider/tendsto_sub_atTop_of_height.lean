module

public import IntermittentField.Frozen.Defs.height
import IntermittentField.Ceiling.Basic.HeightBounds

/-! Proof of the theorem `IntermittentField.tendsto_sub_atTop_of_height`
(`sections/01-statements.tex:403-405`, Remark 3.14 (iv)). `H_m(n) ≤ γ (m - n) log 3`, so
`H_m(n) → λ > 0` forces `γ (m - n) ≥ λ / (2 log 3)` eventually, and `γ → 0`. -/

public section

open Filter Topology
open AnomalousScaling

namespace IntermittentField.Provider

theorem tendsto_sub_atTop_of_height (cstar : ℝ) (hcstar : 0 < cstar)
    (ν γ : ℕ → ℝ) (hν : ∀ N, 0 ≤ ν N) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N) (lam : ℝ) (hlam : 0 < lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    Tendsto (fun N ↦ m N - n N) atTop atTop := by
  have _ := hν -- a source premise; only `ν²` enters
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : ∀ᶠ N in atTop, lam / 2 < height (ν N) (γ N) cstar (m N) (n N) :=
    hlim.eventually (Ioi_mem_nhds (half_lt_self hlam))
  refine tendsto_atTop.2 fun b ↦ ?_
  set B : ℝ := max (b : ℝ) 0 + 1 with hB
  have hB0 : 0 < B := by positivity
  have h2 : ∀ᶠ N in atTop, γ N < lam / (2 * Real.log 3) / B :=
    hγ0.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [h1, h2] with N hN1 hN2
  have h3 := (hN1.trans_le (height_le_mul_sub (ν N) (hγ N) hcstar (hn N)))
  have h4 : lam / (2 * Real.log 3) < γ N * ((m N : ℝ) - n N) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have h5 : γ N * B < lam / (2 * Real.log 3) := by
    rwa [lt_div_iff₀ hB0] at hN2
  have h6 : B < (m N : ℝ) - n N := by
    by_contra hcon
    nlinarith [hγ N, not_lt.1 hcon]
  have h7 : (b : ℝ) ≤ ((m N - n N : ℤ) : ℝ) := by
    push_cast
    linarith [le_max_left (b : ℝ) 0]
  exact_mod_cast h7

end IntermittentField.Provider
