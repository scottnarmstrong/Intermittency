module

public import AnomalousScaling.Frozen.Defs.blockLength
import IntermittentField.Block.Factors.Scales
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two real-variable tools for 08:3-39

* `exconv_abs_log_le_of_tendsto`: a bound `|log x_ν - a_ν| ≤ E_ν` along a filter passes to the limits.
* `exconv_blockLength_threshold`: for small `γ` the block length `h = ⌈κ|log₃ γ|⌉` exceeds a given constant and
  `γ h` is below a given constant.
-/

public section

open Filter Topology AnomalousScaling

namespace IntermittentField

/-- A bound `|log x_ν - a_ν| ≤ E_ν` (with `x_ν > 0`) passes to the limit, which is then positive. -/
theorem exconv_abs_log_le_of_tendsto {ι : Type*} {F : Filter ι} [F.NeBot] {x a E : ι → ℝ}
    {x₀ a₀ E₀ : ℝ} (hx : Tendsto x F (𝓝 x₀)) (ha : Tendsto a F (𝓝 a₀)) (hE : Tendsto E F (𝓝 E₀))
    (h : ∀ᶠ ν in F, 0 < x ν ∧ |Real.log (x ν) - a ν| ≤ E ν) :
    0 < x₀ ∧ |Real.log x₀ - a₀| ≤ E₀ := by
  have hlow : Real.exp (a₀ - E₀) ≤ x₀ := by
    refine le_of_tendsto_of_tendsto ((ha.sub hE).rexp) hx (h.mono fun ν ⟨hpos, hb⟩ ↦ ?_)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hb).1])
  have hx0 : 0 < x₀ := lt_of_lt_of_le (Real.exp_pos _) hlow
  refine ⟨hx0, le_of_tendsto_of_tendsto ?_ hE (h.mono fun ν ⟨_, hb⟩ ↦ hb)⟩
  exact ((Real.continuousAt_log hx0.ne').tendsto.comp hx).sub ha |>.abs

/-- For small `γ`: `C ≤ h` and `γ h ≤ c`, for the block length `h = ⌈κ |log₃ γ|⌉`. -/
theorem exconv_blockLength_threshold {κ : ℝ} (hκ : 2 / 3 < κ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      C ≤ (blockLength κ γ : ℝ) ∧ γ * (blockLength κ γ : ℝ) ≤ c := by
  simpa only [Real.rpow_one] using bkfac_threshold_rpow hκ C one_pos 1 hc

/-- `K √γ |log γ| ≤ 1/3` for small `γ`. -/
theorem exconv_small_sqrt_mul_log (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ δ → K * Real.sqrt γ * |Real.log γ| ≤ 1 / 3 := by
  have h : Tendsto (fun x : ℝ ↦ |K| * |Real.log x * x ^ (1 / 2 : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).abs.const_mul |K|)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)))
  have hu0 : 0 < u := Set.mem_Ioi.1 hu
  refine ⟨u / 2, by linarith, fun γ hγ hγu ↦ ?_⟩
  have h1 := hsub ⟨hγ, by linarith⟩
  have h2 : |K| * |Real.log γ * γ ^ (1 / 2 : ℝ)| < 1 / 3 := h1
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hγ _)] at h2
  rw [Real.sqrt_eq_rpow]
  calc K * γ ^ (1 / 2 : ℝ) * |Real.log γ| = K * (γ ^ (1 / 2 : ℝ) * |Real.log γ|) := by ring
    _ ≤ |K| * (γ ^ (1 / 2 : ℝ) * |Real.log γ|) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ 1 / 3 := by rw [mul_comm (γ ^ (1 / 2 : ℝ))]; linarith

end IntermittentField
