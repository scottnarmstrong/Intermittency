module

public import IntermittentField.Inviscid.PreA.LocalizedError
public import AnomalousScaling.Exports.ABKInputsP3
public import AnomalousScaling.Frozen.Defs.IsShellModel
import IntermittentField.Inviscid.Bridge.Diffusivity

/-! # The sixteenth moment of the localized adjoint error (Lemma 7.1, `E_ν^16`)

ABK (5.8) with `p = 16` on the unit cube, valid for `γ` small (the standing assumption of 07:5). -/

public section

open MeasureTheory AnomalousScaling Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

private theorem sq_mul_abs_log_le {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    s ^ 2 * |Real.log (s ^ 2)| ≤ 2 * s := by
  rw [Real.log_pow, abs_of_nonpos (by
    have := Real.log_nonpos h0.le h1
    push_cast; linarith)]
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
  rw [Real.log_inv] at h
  push_cast
  have : s ^ 2 * (s⁻¹ - 1) = s - s ^ 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg s), sq_nonneg s]

/-- `E_ν^16` has finite expectation, uniformly in the viscosity and the shell model, for `γ` small. -/
theorem ivpre_E_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ ν : {v : ℝ // 0 < v},
        (∫⁻ ω, ivpre_E M ν ω ^ (16 : ℝ) ∂M.P.toMeasure) ≤ B := by
  obtain ⟨γ₀, C, hγ₀, hC, hmain⟩ := Algsuperdiff.Frozen.Section4.s5_error_moment_bound d cstar hc
  set δ := min (min γ₀ (1 / 32)) (1 / (32 * C)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hγ₀ (by norm_num)) (by positivity)
  have hδ1 : δ ≤ 1 / 32 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ γ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ 1 / (32 * C) := min_le_right _ _
  have hδsq : δ ^ 2 ≤ δ := by nlinarith
  refine ⟨δ ^ 2, by positivity, hδsq.trans hδ1, fun γ hγ hle ↦ ?_⟩
  have hγ1 : γ ≤ 1 / 32 := hle.trans (hδsq.trans hδ1)
  have hγ₀' : γ ≤ γ₀ := hle.trans (hδsq.trans hδ2)
  set L := |Real.log γ| with hL
  have hs0 : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hsγ : Real.sqrt γ ≤ δ := by
    rw [Real.sqrt_le_left hδ0.le]; exact hle
  have hL0 : 0 < L := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hγ (by linarith))
  have hp : (16 : ℝ) ≤ C⁻¹ * γ⁻¹ * L⁻¹ := by
    have h1 : γ * L ≤ 2 * Real.sqrt γ := by
      have := sq_mul_abs_log_le hs0 (by nlinarith [Real.sq_sqrt hγ.le] : Real.sqrt γ ≤ 1)
      rwa [Real.sq_sqrt hγ.le] at this
    have h2 : 16 * C * (γ * L) ≤ 1 := by
      calc _ ≤ 16 * C * (2 * δ) := mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (by positivity)
        _ ≤ 16 * C * (2 * (1 / (32 * C))) := by gcongr
        _ = 1 := by field_simp; norm_num
    rw [show C⁻¹ * γ⁻¹ * L⁻¹ = 1 / (C * (γ * L)) by field_simp, le_div_iff₀ (by positivity)]
    linarith
  have key : ∀ M' : ABKModel d, Disorder.cstar M' = cstar → M'.gamma = γ →
      (∫⁻ omega, Algsuperdiff.Section5.Support.localizedError M' 0 0 omega ^ (16 : ℝ)
        ∂(Cutoff.cutoffSampleLaw M').toMeasure) ≤
        ENNReal.ofReal (C * (Real.sqrt 16 + Real.sqrt L) * Real.sqrt γ * L ^ 3) ^ (16 : ℝ) := by
    intro M' h1 h2
    have h := hmain M' h1 (h2 ▸ hγ₀') 16 0 0 (by norm_num) (h2 ▸ hp)
    rwa [h2] at h
  refine ⟨ENNReal.ofReal (C * (Real.sqrt 16 + Real.sqrt L) * Real.sqrt γ * L ^ 3) ^ (16 : ℝ),
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top, fun M hM ν ↦ ?_⟩
  rw [ivpre_lintegral_E_rpow M (ivbridge_shellLaw M hM hc) ν 16]
  exact key _ hM.2.1 hM.1

end IntermittentField
