module

public import IntermittentField.Frozen.Defs.height
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.sigmaBar
import IntermittentField.Frozen.abs_log_sigmaBar_div_sub_height_le
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale normalization for the equipartition limits. -/

public section

open Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

private theorem equi_sqrt_mul_abs_log_tendsto {γ : ℕ → ℝ}
    (hγ : ∀ i, 0 < γ i) (hγ0 : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun i ↦ Real.sqrt (γ i) * |Real.log (γ i)|) atTop (𝓝 0) := by
  have hγ' : Tendsto γ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ0, Eventually.of_forall hγ⟩
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).comp hγ'
  have ha := h.abs
  rw [abs_zero] at ha
  refine ha.congr fun i ↦ ?_
  simp only [Function.comp_apply, abs_mul, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_comm]

/-- The annealed diffusivity ratio approaches the exponential of the limiting height. -/
theorem equi_sigmaBar_ratio_tendsto {d : ℕ} (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {γ : ℕ → ℝ} (hγ : ∀ i, 0 < γ i)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {M : ℕ → ABKModel d}
    (hM : ∀ i, IsShellModel (M i) (γ i) cstar) (hRot : ∀ i, IsRotationInvariant (M i))
    {m n : ℕ → ℤ} (hn : ∀ i, n i + 2 ≤ m i) {lam : ℝ}
    (hlim : Tendsto (fun i ↦ height (M i).nu (γ i) cstar (m i) (n i)) atTop (𝓝 lam)) :
    Tendsto (fun i ↦ sigmaBar (M i) (m i) / sigmaBar (M i) (n i)) atTop (𝓝 (Real.exp lam)) := by
  obtain ⟨δ, C, hδ, hclose⟩ := abs_log_sigmaBar_div_sub_height_le d hd cstar hcstar
  have herr : Tendsto (fun i ↦ C * (Real.sqrt (γ i) * |Real.log (γ i)|) +
      (γ i * (2 * Real.log 3))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      ((equi_sqrt_mul_abs_log_tendsto hγ hγ0).const_mul C).add (hγ0.mul_const (2 * Real.log 3))
  have hbound : ∀ᶠ i in atTop,
      |Real.log (sigmaBar (M i) (m i) / sigmaBar (M i) (n i)) -
          height (M i).nu (γ i) cstar (m i) (n i)| ≤
        C * (Real.sqrt (γ i) * |Real.log (γ i)|) + γ i * (2 * Real.log 3) := by
    filter_upwards [hγ0.eventually (gt_mem_nhds hδ)] with i hi
    convert hclose (γ i) (hγ i) hi.le (M i) (hM i) (hRot i) (n i) (m i) (hn i) using 1
    ring
  have hdiff : Tendsto (fun i ↦ Real.log (sigmaBar (M i) (m i) / sigmaBar (M i) (n i)) -
      height (M i).nu (γ i) cstar (m i) (n i)) atTop (𝓝 0) :=
    squeeze_zero_norm' hbound herr
  have hlog : Tendsto (fun i ↦ Real.log (sigmaBar (M i) (m i) / sigmaBar (M i) (n i)))
      atTop (𝓝 lam) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add hlim
  have hs (i : ℕ) (k : ℤ) : 0 < sigmaBar (M i) k := (Annealed.sigmaBar (M i) k).2
  exact (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr fun i ↦
    Real.exp_log (div_pos (hs i _) (hs i _))

end IntermittentField
