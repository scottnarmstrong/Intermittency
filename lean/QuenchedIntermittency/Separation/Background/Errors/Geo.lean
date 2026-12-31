module

public import QuenchedIntermittency.Separation.Background.Errors.Defs
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# The annuli `R_i` cover `□_r ∖ □_{k+D}` (*Quenched intermittency*, Lemma 10.1)

`sections/08-separation.tex:16`: the central term of `Y_{k+D_*}` and the annuli `R_i`,
`k + D_* ≤ i ≤ r`, cover `□_r`.
-/

public section

open Homogenization
open AnomalousScaling

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- A point of `□_r` outside `□_{k+D}` lies in an annulus `R_i` with `k + D ≤ i ≤ r`
(the index is `⌊log₃(3|z|)⌋`, so that `3^{i-1} ≤ |z| < 3^i`). -/
theorem qibackA_exists_annulus {z : Vec d} {k D r : ℤ} (hz : z ∈ cube (0 : Vec d) r)
    (hz' : z ∉ cube (0 : Vec d) (k + D)) :
    ∃ i : ℤ, k + D ≤ i ∧ i ≤ r ∧ z ∈ qibAnn d i := by
  rw [mem_cube_iff_norm_sub_lt, sub_zero] at hz hz'
  rw [not_lt] at hz'
  have h0 : (0 : ℝ) < 3 ^ (k + D) / 2 := by positivity
  have hzpos : 0 < ‖z‖ := h0.trans_le hz'
  have h3 : (0 : ℝ) < 3 * ‖z‖ := by positivity
  set i : ℤ := Int.log 3 (3 * ‖z‖) with hi
  have hlo : ((3 : ℕ) : ℝ) ^ i ≤ 3 * ‖z‖ := Int.zpow_log_le_self (by norm_num) h3
  have hhi : 3 * ‖z‖ < ((3 : ℕ) : ℝ) ^ (i + 1) := Int.lt_zpow_succ_log_self (by norm_num) _
  push_cast at hlo hhi
  have hp : (3 : ℝ) ^ (i + 1) = 3 * 3 ^ i := by rw [zpow_add_one₀ (by norm_num)]; ring
  have hp' : (3 : ℝ) ^ i = 3 * 3 ^ (i - 1) := by
    have := zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0) (i - 1)
    rw [sub_add_cancel] at this
    rw [this]; ring
  have hpos : (0 : ℝ) < 3 ^ (i - 1) := by positivity
  refine ⟨i, ?_, ?_, ?_, ?_⟩
  · have : (3 : ℝ) ^ (k + D) ≤ 3 * ‖z‖ := by linarith only [hz', h0]
    exact (Int.zpow_le_iff_le_log (by norm_num) h3).1 (by exact_mod_cast this)
  · have h1 : (3 : ℝ) ^ (i - 1) < 3 ^ r := by
      have : (3 : ℝ) ^ r > 0 := by positivity
      linarith only [hlo, hp', hz, this]
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h1
    lia
  · linarith only [hlo, hp', hpos]
  · linarith only [hhi, hp, hpos, (by positivity : (0 : ℝ) < 3 ^ i)]

end QuenchedIntermittency.Separation
