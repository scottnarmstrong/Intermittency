module

public import QuenchedIntermittency.Common.Rates.LogRate

/-!
# From the `EReal` log rate to the real one (*Quenched intermittency*)

`IsInviscidExponent`, `IsDissipationExponent` state `N⁻¹ log₃ x_N → x` in `EReal`; *The intermittent field*'s results
(`quenched_exponents`, `exists_inviscidExponent`) state `log₃ (x_N).toReal / N → x` in `ℝ`. A real limit of the first
forces `0 < x_N < ⊤` eventually, hence the second with the same limit (`qizero_tendsto_real_of_logRate`).
-/

public section

open Filter Topology

namespace QuenchedIntermittency.Zero

/-- A real limit of the `EReal` log rate is the limit of the real log rate. -/
theorem qizero_tendsto_real_of_logRate {z : ℕ → ENNReal} {x : ℝ}
    (h : Tendsto (fun k : ℕ ↦ ENNReal.log (z k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
      (𝓝 (x : EReal))) :
    Tendsto (fun k : ℕ ↦ Real.logb 3 (z k).toReal / ((k : ℝ) + 2)) atTop (𝓝 x) := by
  have hev : ∀ᶠ k : ℕ in atTop, 0 < z k ∧ z k < ⊤ := by
    have hmem : Set.Ioo (⊥ : EReal) ⊤ ∈ 𝓝 (x : EReal) :=
      isOpen_Ioo.mem_nhds ⟨EReal.bot_lt_coe x, EReal.coe_lt_top x⟩
    filter_upwards [h.eventually hmem] with k hk
    have hc : (0 : EReal) < ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) := by
      have : (0 : ℝ) < (((k : ℝ) + 2) * Real.log 3)⁻¹ :=
        inv_pos.2 (mul_pos (by positivity) (Real.log_pos (by norm_num)))
      exact_mod_cast this
    refine ⟨pos_iff_ne_zero.2 fun h0 ↦ ?_, lt_top_iff_ne_top.2 fun h0 ↦ ?_⟩
    · rw [h0, ENNReal.log_zero, EReal.bot_mul_of_pos hc] at hk
      exact lt_irrefl _ hk.1
    · rw [h0, ENNReal.log_top, EReal.top_mul_of_pos hc] at hk
      exact lt_irrefl _ hk.2
  have h2 := EReal.tendsto_coe.1 (h.congr' (hev.mono fun k hk ↦ Common.qicommon_logRate_eq hk.1 hk.2 _))
  exact h2

/-- Uniqueness of the real limit of an `EReal` log rate that also has a real log rate. -/
theorem qizero_eq_of_logRate {z : ℕ → ENNReal} {x y : ℝ}
    (hx : Tendsto (fun k : ℕ ↦ ENNReal.log (z k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
      (𝓝 (x : EReal)))
    (hy : Tendsto (fun k : ℕ ↦ Real.logb 3 (z k).toReal / ((k : ℝ) + 2)) atTop (𝓝 y)) : x = y :=
  tendsto_nhds_unique (qizero_tendsto_real_of_logRate hx) hy

end QuenchedIntermittency.Zero
