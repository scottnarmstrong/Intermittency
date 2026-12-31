module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Heights.Profile
import IntermittentField.Heights.Sigma
import IntermittentField.Frozen.height_eq_log_profile_div
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Proof of the theorem `IntermittentField.abs_log_sigmaBar_div_sub_height_le`
(`sections/01-statements.tex:70-87`, proof `sections/03-block.tex:14`). With `C₀` the constant of
(2.3) and `γ₀` so small that `C₀ √γ |log γ| ≤ 1/2`, `|log (σ̄_l / S_l)| ≤ 2 C₀ √γ |log γ|` for
`l ∈ {m, n}`, and `log (S_m/S_n) - H_m(n) = log (S_{n+2}/S_n) ∈ [0, 2 γ log 3]`; `C = 4 C₀`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

private theorem exists_small (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ δ → K * Real.sqrt γ * |Real.log γ| ≤ 1 / 2 := by
  have h := ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).const_mul K).abs
  have h' := h.eventually (Iio_mem_nhds (show |K * 0| < 1 / 2 by simp))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h'
  refine ⟨u / 2, by linarith [Set.mem_Ioi.1 hu], fun γ hγ hγu ↦ ?_⟩
  have := hsub ⟨hγ, by linarith [Set.mem_Ioi.1 hu]⟩
  simp only [Set.mem_ofPred_eq, abs_mul, Real.sqrt_eq_rpow] at this ⊢
  calc K * γ ^ (1 / 2 : ℝ) * |Real.log γ| = K * (|Real.log γ| * γ ^ (1 / 2 : ℝ)) := by ring
    _ ≤ |K| * (|Real.log γ| * |γ ^ (1 / 2 : ℝ)|) := by
      rw [abs_of_pos (Real.rpow_pos_of_pos hγ _)]
      exact mul_le_mul (le_abs_self _) le_rfl (by positivity) (abs_nonneg _)
    _ ≤ 1 / 2 := this.le

private theorem abs_log_div_le {σ S ε : ℝ} (hσ : 0 < σ) (hS : 0 < S) (hε : ε ≤ 1 / 2)
    (h : |σ - S| ≤ ε * σ) : |Real.log (σ / S)| ≤ 2 * ε := by
  have h1 := abs_le.1 h
  have hε0 : 0 ≤ ε := by
    have := (abs_nonneg _).trans h
    nlinarith
  have hq : 0 < σ / S := by positivity
  rw [abs_le]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hq
    rw [inv_div] at this
    have h2 : 1 - S / σ ≥ -ε := by
      rw [ge_iff_le, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hσ]; nlinarith
    linarith
  · have := Real.log_le_sub_one_of_pos hq
    have h2 : σ / S - 1 ≤ 2 * ε := by
      rw [div_sub_one hS.ne', div_le_iff₀ hS]; nlinarith
    linarith

theorem abs_log_sigmaBar_div_sub_height_le (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m →
      |Real.log (sigmaBar M m / sigmaBar M n) - height M.nu γ cstar m n| ≤
        C * Real.sqrt γ * |Real.log γ| + 2 * γ * Real.log 3 := by
  obtain ⟨γ₁, C₀, hγ₁, hbd⟩ := exists_abs_sigmaBar_sub_profile_le d cstar hcstar.1
  obtain ⟨δ, hδ, hsm⟩ := exists_small |C₀|
  refine ⟨min γ₁ δ, 4 * |C₀|, lt_min hγ₁ hδ, fun γ hγ hγ₀ M hM _ n m hnm ↦ ?_⟩
  have hc := hcstar.1
  have hε := hsm γ hγ (hγ₀.trans (min_le_right _ _))
  have hbound : ∀ l : ℤ, |Real.log (sigmaBar M l / profile M.nu γ cstar l)| ≤
      2 * (|C₀| * Real.sqrt γ * |Real.log γ|) := fun l ↦ by
    have hpos : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
    refine abs_log_div_le hpos (profile_pos hγ hc _) hε ?_
    refine (hbd γ hγ (hγ₀.trans (min_le_left _ _)) M hM l).trans ?_
    gcongr
    exact le_abs_self _
  have hσm : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hσn : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hSm := profile_pos (ν := M.nu) hγ hc (m : ℝ)
  have hSn := profile_pos (ν := M.nu) hγ hc (n : ℝ)
  have hSn2 := profile_pos (ν := M.nu) hγ hc ((n : ℝ) + 2)
  have hH : height M.nu γ cstar m n =
      Real.log (profile M.nu γ cstar m) - Real.log (profile M.nu γ cstar ((n : ℝ) + 2)) := by
    rw [height_eq_log_profile_div M.nu hγ hc (by omega), Real.log_div hSm.ne' hSn2.ne']
  have hstep := log_profile_sub_mem (ν := M.nu) hγ hc (x := (n : ℝ)) (y := (n : ℝ) + 2)
    (by linarith)
  have hm := hbound m
  have hn := hbound n
  rw [Real.log_div hσm.ne' hSm.ne'] at hm
  rw [Real.log_div hσn.ne' hSn.ne'] at hn
  rw [Real.log_div hσm.ne' hσn.ne', hH]
  rw [abs_le] at hm hn ⊢
  have e : γ * ((n : ℝ) + 2 - n) * Real.log 3 = 2 * γ * Real.log 3 := by ring
  rw [e] at hstep
  constructor <;> nlinarith [hstep.1, hstep.2, hm.1, hm.2, hn.1, hn.2]

end IntermittentField.Provider
