module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import QuenchedIntermittency.Common.Rates.LogRate

/-! # Rates of a second moment and of a higher moment (proof of Corollary 3.8(b), `07:112`)

If `N⁻¹ log₃ X₂(N) → γ > 0` and `X₂(N)^{p/2} ≤ X_p(N)` (Jensen), then `liminf N⁻¹ log₃ X_p(N) ≥ pγ/2`;
both in `EReal`. -/

public section

open Filter Topology

namespace QuenchedIntermittency.Flat

/-- The `EReal` rates of `X₂` and `X` from the real rate of `X₂` and `X₂^{p/2} ≤ X`. -/
theorem qievery_rate_two_of_jensen {X₂ X : ℕ → ℝ} {γ p : ℝ} (hγ : 0 < γ) (hp : 2 ≤ p)
    (h₂ : ∀ k, 0 ≤ X₂ k) (hlim : Tendsto (fun k : ℕ ↦ Real.logb 3 (X₂ k) / ((k : ℝ) + 2)) atTop (𝓝 γ))
    (hJ : ∀ k, X₂ k ^ (p / 2) ≤ X k) :
    Tendsto (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal (X₂ k)) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (γ : EReal)) ∧
      ((p * γ / 2 : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal (X k)) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  have hXpos : ∀ᶠ k : ℕ in atTop, 0 < X₂ k := by
    filter_upwards [hlim.eventually (lt_mem_nhds hγ)] with k hk
    refine lt_of_le_of_ne (h₂ k) fun h0 ↦ ?_
    rw [← h0, Real.logb_zero, zero_div] at hk
    exact lt_irrefl _ hk
  refine ⟨Common.qicommon_tendsto_logRate ?_ ?_, Common.qicommon_liminf_logRate_ge ?_⟩
  · exact hXpos.mono fun k hk ↦ ⟨ENNReal.ofReal_pos.2 hk, ENNReal.ofReal_lt_top⟩
  · exact hlim.congr fun k ↦ by rw [ENNReal.toReal_ofReal (h₂ k)]
  · intro ε hε
    have hp0 : 0 < p := by linarith
    have hδ : 0 < 2 * ε / p := by positivity
    filter_upwards [hlim.eventually (lt_mem_nhds (show γ - 2 * ε / p < γ by linarith)), hXpos]
      with k hk hk0
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h3 : (3 : ℝ) ^ ((γ - 2 * ε / p) * ((k : ℝ) + 2)) < X₂ k :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) hk0).1 ((lt_div_iff₀ hk2).1 hk)
    refine ENNReal.ofReal_le_ofReal ?_
    calc (3 : ℝ) ^ ((p * γ / 2 - ε) * ((k : ℝ) + 2))
        = ((3 : ℝ) ^ ((γ - 2 * ε / p) * ((k : ℝ) + 2))) ^ (p / 2) := by
          rw [← Real.rpow_mul (by norm_num)]
          congr 1
          field_simp
      _ ≤ X₂ k ^ (p / 2) := Real.rpow_le_rpow (by positivity) h3.le (by positivity)
      _ ≤ X k := hJ k

end QuenchedIntermittency.Flat
