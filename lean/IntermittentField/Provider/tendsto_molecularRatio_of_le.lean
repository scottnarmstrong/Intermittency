module

public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
import IntermittentField.Ceiling.Basic.Molecular
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Proof of the theorem `IntermittentField.tendsto_molecularRatio_of_le`
(`sections/01-statements.tex:403-405`, Remark 3.14 (iii)).
`ϱ_n = 3^{4γ} ϱ_{n+2} ≤ 3^{4γ} C_mol / h`, where `3^{4γ} → 1` and `h = ⌈κ |log₃ γ|⌉ → ∞` as `γ → 0`. -/

public section

open Filter Topology
open AnomalousScaling

namespace IntermittentField.Provider

theorem tendsto_molecularRatio_of_le (cstar : ℝ) (hcstar : 0 < cstar) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) (Cmol : ℝ)
    (ν γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0)) (n : ℕ → ℤ)
    (hmol : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ Cmol / blockLength κ (γ N)) :
    Tendsto (fun N ↦ molecularRatio (ν N) (γ N) cstar (n N)) atTop (𝓝 0) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hγ' : Tendsto γ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall hγ⟩
  have hlog : Tendsto (fun N ↦ |Real.log (γ N)|) atTop atTop :=
    tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hγ')
  have hh : Tendsto (fun N ↦ ((blockLength κ (γ N) : ℤ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun N ↦ Int.le_ceil _) ?_
    have := (hlog.atTop_div_const hl3).const_mul_atTop (show 0 < κ by linarith [hκ.1])
    simpa only [Real.logb, abs_div, abs_of_pos hl3] using this
  have h3 : Tendsto (fun N ↦ (3 : ℝ) ^ (4 * γ N)) atTop (𝓝 1) := by
    have h4 : Tendsto (fun N ↦ 4 * γ N) atTop (𝓝 0) := by simpa using hγ0.const_mul 4
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).rpow h4 (Or.inl (by norm_num))
  have hup := h3.mul (tendsto_const_nhds.div_atTop hh (a := Cmol))
  rw [mul_zero] at hup
  refine squeeze_zero (fun N ↦ molecularRatio_nonneg _ (hγ N) hcstar _) (fun N ↦ ?_) hup
  rw [molecularRatio_eq_mul_add_two _ hcstar]
  exact mul_le_mul_of_nonneg_left (hmol N) (by positivity)

end IntermittentField.Provider
