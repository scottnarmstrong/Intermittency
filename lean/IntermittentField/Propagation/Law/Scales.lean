module

public import IntermittentField.Frozen.Defs.profile
public import IntermittentField.Frozen.Defs.height
public import AnomalousScaling.Frozen.Defs.molecularRatio
import IntermittentField.Frozen.exp_two_mul_height_and_bounds
import IntermittentField.Frozen.height_eq_log_profile_div
import IntermittentField.Heights.Profile
import IntermittentField.Ceiling.Basic.Molecular

/-! # Increments of `log S` over one block (`04:171`, Lemma 2.4(1))

For a block of `h` scales starting at `s`, `γ h log 3 / (1 + ϱ_s) ≤ log S_{s+h} - log S_s ≤ γ h log 3`,
and the molecular ratio decreases with the scale. -/

public section

open AnomalousScaling

namespace IntermittentField

/-- `ϱ_l` decreases with the scale. -/
theorem pglaw_molecular_anti (ν : ℝ) {γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) {l l' : ℤ}
    (h : l ≤ l') : molecularRatio ν γ cstar l' ≤ molecularRatio ν γ cstar l := by
  unfold molecularRatio
  have h1 : (3 : ℝ) ^ (2 * γ * (l : ℝ)) ≤ (3 : ℝ) ^ (2 * γ * (l' : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : (l : ℝ) ≤ l' := by exact_mod_cast h
      nlinarith)
  have h2 : 0 < cstar * (3 : ℝ) ^ (2 * γ * (l : ℝ)) := by positivity
  exact div_le_div_of_nonneg_left (by positivity) h2 (mul_le_mul_of_nonneg_left h1 hc.le)

/-- One block: `log S_{s+h} - log S_s ∈ [γ h log 3 / (1 + ϱ_s), γ h log 3]`. -/
theorem pglaw_increment {cstar : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    {ν : ℝ} (hν : 0 ≤ ν) (s : ℤ) {h : ℤ} (hh : 0 ≤ h) :
    γ * h * Real.log 3 / (1 + molecularRatio ν γ cstar s) ≤
        Real.log (profile ν γ cstar ((s + h : ℤ) : ℝ)) - Real.log (profile ν γ cstar (s : ℝ)) ∧
      Real.log (profile ν γ cstar ((s + h : ℤ) : ℝ)) - Real.log (profile ν γ cstar (s : ℝ)) ≤
        γ * h * Real.log 3 := by
  have hlm : s - 2 ≤ s + h - 2 := by omega
  obtain ⟨-, hlow, -⟩ := exp_two_mul_height_and_bounds cstar hc γ hγ ν hν (s - 2) (s + h) hlm
  rw [height_eq_log_profile_div ν hγ.1 hc.1 hlm, sub_add_cancel] at hlow
  have hp := profile_pos (ν := ν) hγ.1 hc.1
  rw [Real.log_div (hp _).ne' (hp _).ne'] at hlow
  have e : γ * (((s + h : ℤ) : ℝ) - ((s - 2 : ℤ) : ℝ) - 2) * Real.log 3 = γ * h * Real.log 3 := by
    push_cast; ring
  have e3 : ((s - 2 : ℤ) : ℝ) + 2 = (s : ℝ) := by push_cast; ring
  rw [e, e3] at hlow
  refine ⟨(le_max_left _ _).trans hlow, ?_⟩
  have := (log_profile_sub_mem (ν := ν) hγ.1 hc.1 (x := (s : ℝ)) (y := ((s + h : ℤ) : ℝ))
    (by exact_mod_cast (by omega : s ≤ s + h))).2
  have e2 : γ * (((s + h : ℤ) : ℝ) - s) * Real.log 3 = γ * h * Real.log 3 := by push_cast; ring
  linarith

end IntermittentField
