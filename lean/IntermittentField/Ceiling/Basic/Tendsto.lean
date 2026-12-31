module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Two limit tools for Remark 3.14

`sections/01-statements.tex:403-405`: sequences at distance `≤ b N → 0` have the same limits, and
`√γ |log γ| → 0` along `γ → 0` with `γ > 0`. -/

public section

open Filter Topology

namespace IntermittentField

theorem tendsto_iff_of_abs_sub_le {f g b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ N in atTop, |f N - g N| ≤ b N) (l : ℝ) :
    Tendsto f atTop (𝓝 l) ↔ Tendsto g atTop (𝓝 l) := by
  have hd : Tendsto (fun N ↦ dist (f N) (g N)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun N ↦ dist_nonneg)
      (h.mono fun N hN ↦ by rwa [Real.dist_eq]) hb
  refine ⟨fun hf ↦ hf.congr_dist hd, fun hg ↦ hg.congr_dist ?_⟩
  simpa only [dist_comm] using hd

theorem tendsto_sqrt_mul_abs_log {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun N ↦ Real.sqrt (γ N) * |Real.log (γ N)|) atTop (𝓝 0) := by
  have h : Tendsto γ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall hγ⟩
  have := ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).comp h).abs
  simpa only [Function.comp_def, abs_mul, abs_zero, Real.sqrt_eq_rpow, mul_comm,
    abs_of_pos (Real.rpow_pos_of_pos (hγ _) _)] using this

end IntermittentField
