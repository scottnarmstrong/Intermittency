module

public import IntermittentField.Genealogy.Config.Start
import IntermittentField.Frozen.height_eq_log_profile_div
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Heights.Profile

/-! # The scale `s_*` of the continuing marks (Step 4 of Lemma 9.2, `06:84-88`)

`gnsplitS l_- m₀ h` is the largest integer `s ≤ l_- - 2h` with `m₀ - s ∈ h ℤ`. The heights at the outer scale `s`
and at `m₀` differ by `O(γ (m₀ - s))`, and pair scales below `s - 2` are those of `m₀`. -/

public section

open Filter Topology Homogenization

namespace IntermittentField

/-- The largest `s ≤ l_- - 2h` with `m₀ - s ∈ h ℤ` (`06:84`). -/
@[expose] def gnsplitS (lm m0 h : ℤ) : ℤ := lm - 2 * h - ((lm - 2 * h - m0) % h)

theorem gnsplitS_le {lm m0 h : ℤ} (hh : 0 < h) : gnsplitS lm m0 h ≤ lm - 2 * h := by
  unfold gnsplitS; linarith [Int.emod_nonneg (lm - 2 * h - m0) hh.ne']

theorem gnsplitS_gt {lm m0 h : ℤ} (hh : 0 < h) : lm - 3 * h < gnsplitS lm m0 h := by
  unfold gnsplitS; linarith [Int.emod_lt_of_pos (lm - 2 * h - m0) hh]

theorem gnsplitS_dvd (lm m0 h : ℤ) : m0 - gnsplitS lm m0 h = h * (-((lm - 2 * h - m0) / h)) := by
  have := Int.emod_def (lm - 2 * h - m0) h
  unfold gnsplitS; linarith

/-- `H_s(l) → L` if `H_{m₀}(l) → L`, `l + 2 ≤ s ≤ m₀` eventually and `m₀ - s = O(h)` with `γ h → 0`. -/
theorem gnsplit_height_shift {ν γ : ℕ → ℝ} {cstar : ℝ} (hγ : ∀ N, 0 < γ N) (hc : 0 < cstar)
    {m0 s l h : ℕ → ℤ} (hl : ∀ᶠ N in atTop, l N + 2 ≤ s N) (hs : ∀ N, s N ≤ m0 N)
    (hbd : ∃ C : ℝ, ∀ᶠ N in atTop, ((m0 N - s N : ℤ) : ℝ) ≤ C * h N)
    (hγh : Tendsto (fun N ↦ γ N * (h N : ℝ)) atTop (𝓝 0)) {L : ℝ}
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m0 N) (l N)) atTop (𝓝 L)) :
    Tendsto (fun N ↦ height (ν N) (γ N) cstar (s N) (l N)) atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := hbd
  have hz : Tendsto (fun N ↦ Real.log (profile (ν N) (γ N) cstar (m0 N) / profile (ν N) (γ N) cstar (s N)))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun N ↦ ?_) ?_ (by simpa using hγh.mul_const (C * Real.log 3))
    · have := (height_sub_mem (ν := ν N) (hγ N) hc (m := m0 N) (l := s N - 2) (l' := m0 N - 2)
        (by have := hs N; omega) le_rfl).1
      rw [height_eq_log_profile_div _ (hγ N) hc (by have := hs N; omega),
        height_eq_log_profile_div _ (hγ N) hc (by omega)] at this
      simpa using this
    · filter_upwards [hC] with N hN
      have := (height_sub_mem (ν := ν N) (hγ N) hc (m := m0 N) (l := s N - 2) (l' := m0 N - 2)
        (by have := hs N; omega) le_rfl).2
      rw [height_eq_log_profile_div _ (hγ N) hc (by have := hs N; omega),
        height_eq_log_profile_div _ (hγ N) hc (by omega)] at this
      have h6 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have h7 : ((m0 N - 2 : ℤ) : ℝ) - (s N - 2 : ℤ) ≤ C * h N := by push_cast at hN ⊢; linarith
      simp only [Int.cast_sub, Int.cast_ofNat, sub_add_cancel, div_self (profile_pos (hγ N) hc _).ne',
        Real.log_one, sub_zero] at this
      calc _ ≤ γ N * ((m0 N : ℝ) - 2 - ((s N : ℝ) - 2)) * Real.log 3 := this
        _ ≤ γ N * (C * h N) * Real.log 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by push_cast at h7; linarith) (hγ N).le) h6
        _ = _ := by ring
  have := hlim.sub hz
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [hl] with N hN
  rw [gndesc_height_eq_sub (hγ N) hc hN (hs N)]

end IntermittentField
