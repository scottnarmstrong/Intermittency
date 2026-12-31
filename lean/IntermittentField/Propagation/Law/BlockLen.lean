module

public import AnomalousScaling.Frozen.Defs.blockLength
import IntermittentField.Block.Factors.Scales
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The block length along a sequence `γ_N → 0`

`h_N = ⌈κ |log_3 γ_N|⌉ → ∞` and `γ_N h_N → 0` (`04:171`). -/

public section

open Filter Topology AnomalousScaling

namespace IntermittentField

/-- The block length tends to infinity as `γ → 0`. -/
theorem pglaw_blockLength_atTop {κ : ℝ} (hκ : 0 < κ) {γ : ℕ → ℝ} (hpos : ∀ N, 0 < γ N)
    (hγ : Tendsto γ atTop (𝓝 0)) : Tendsto (fun N ↦ (blockLength κ (γ N) : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun N ↦ Real.log (γ N)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hγ, Eventually.of_forall hpos⟩)
  have hf : Tendsto (fun N ↦ κ * (-Real.log (γ N)) / Real.log 3) atTop atTop :=
    ((tendsto_neg_atBot_atTop.comp hlog).const_mul_atTop hκ).atTop_div_const
      (Real.log_pos (by norm_num))
  refine tendsto_atTop_mono (fun N ↦ ?_) hf
  refine (Int.le_ceil _).trans' ?_
  rw [mul_div_assoc, Real.logb, neg_div]
  exact mul_le_mul_of_nonneg_left (neg_le_abs _) hκ.le

/-- `γ h → 0`. -/
theorem pglaw_blockLength_mul {κ : ℝ} (hκ : 2 / 3 < κ) {γ : ℕ → ℝ} (hpos : ∀ N, 0 < γ N)
    (hγ : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun N ↦ γ N * (blockLength κ (γ N) : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨γ₀, h0, -, H⟩ := bkfac_threshold hκ (c := ε / 2) (by positivity)
  filter_upwards [hγ.eventually (ge_mem_nhds h0)] with N hN
  obtain ⟨hh, hb⟩ := H (γ N) (hpos N) hN
  have : 0 ≤ γ N * (blockLength κ (γ N) : ℝ) := by have := hpos N; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg this]
  have : γ N * (blockLength κ (γ N) : ℝ) ≤ ε / 2 := hb
  linarith

end IntermittentField
