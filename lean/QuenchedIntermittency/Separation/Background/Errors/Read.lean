module

public import QuenchedIntermittency.Separation.Background.Errors.Defs

/-!
# Where `Y_i` observes the shell `j_k` (`l.sep.background`)

`sections/08-separation.tex:22-24`: `Y_i` observes the shells `k ≤ i - N` on the annulus `R_i` (through `Z_i`,
the annulus terms and the central term) and the shell `i - D_*` on `□_i`.  `qibRead d i k` is this set for the
shell `k`.  For `i + 3 ≤ j` the sets of `i` and `j` at the same shell are at distance at least `√d 3^k`
(`7·3^i ≥ √d 3^{i-N}`, as `3^N ≥ 100 d`).
-/

public section

open Homogenization AnomalousScaling

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The set where `Y_i` observes the shell `k`: `R_i` if `k ≤ i - N`, together with `□_i` if `k = i - D_*`. -/
@[expose] def qibRead (d : ℕ) (i k : ℤ) : Set (Vec d) :=
  ({_z | k ≤ i - qibN d} ∩ qibAnn d i) ∪ ({_z | k = i - qibDs d} ∩ cube 0 i)

theorem qibAnn_isOpen (i : ℤ) : IsOpen (qibAnn d i) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem qibRead_measurable (i k : ℤ) : MeasurableSet (qibRead d i k) :=
  ((MeasurableSet.const _).inter (qibAnn_isOpen i).measurableSet).union
    ((MeasurableSet.const _).inter (cube_isDomain 0 i).1.measurableSet)

/-- `√d ≤ 3^N`. -/
theorem qibSqrt_le [NeZero d] : Real.sqrt d ≤ (3 : ℝ) ^ qibN d := by
  have h1 := qibCd_ge d
  have h2 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have h3 : Real.sqrt d ≤ d := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [h2]
  exact h3.trans (by unfold qibCd at h1; linarith only [h1, h2])

/-- The sets on which `Y_i` and `Y_j`, `i + 3 ≤ j`, observe the shell `k` are `√d 3^k` apart. -/
theorem qibRead_sep [NeZero d] {i j k : ℤ} (hij : i + 3 ≤ j) {x y : Vec d} (hx : x ∈ qibRead d i k)
    (hy : y ∈ qibRead d j k) : Real.sqrt d * (3 : ℝ) ^ k ≤ ‖x - y‖ := by
  have hD : qibDs d = qibN d + 2 := rfl
  have hp := fun n : ℤ ↦ zpow_pos (show (0 : ℝ) < 3 by norm_num) n
  -- the shell `k` is below `i - N` and `y` is in the annulus of `j`
  have hk : k ≤ i - qibN d ∧ 9 / 10 * (3 : ℝ) ^ (j - 1) < ‖y‖ := by
    rcases hy with ⟨hk1, hy1⟩ | ⟨hk2, _⟩
    · refine ⟨?_, hy1.1⟩
      rcases hx with ⟨hk, _⟩ | ⟨hk, _⟩
      · exact hk
      · simp only [Set.mem_ofPred_eq] at hk; lia
    · exfalso
      simp only [Set.mem_ofPred_eq] at hk2
      rcases hx with ⟨hk, _⟩ | ⟨hk, _⟩ <;> simp only [Set.mem_ofPred_eq] at hk <;> lia
  have hxn : ‖x‖ < 11 / 10 * (3 : ℝ) ^ i := by
    rcases hx with ⟨_, hx1⟩ | ⟨_, hx2⟩
    · exact hx1.2
    · have := mem_cube_iff_norm_sub_lt.1 hx2
      rw [sub_zero] at this
      linarith only [this, hp i]
  have hj : (3 : ℝ) ^ (i + 2) ≤ (3 : ℝ) ^ (j - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by lia)
  have hi2 : (3 : ℝ) ^ (i + 2) = 9 * 3 ^ i := by
    rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have hk3 : Real.sqrt d * (3 : ℝ) ^ k ≤ 3 ^ i := by
    calc Real.sqrt d * (3 : ℝ) ^ k ≤ (3 : ℝ) ^ qibN d * (3 : ℝ) ^ (i - qibN d) := by
          refine mul_le_mul qibSqrt_le (zpow_le_zpow_right₀ (by norm_num) hk.1) (hp k).le (by positivity)
      _ = 3 ^ i := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have := norm_sub_norm_le y x
  rw [norm_sub_rev] at this
  linarith only [this, hk.2, hj, hi2, hxn, hk3, hp i]

end QuenchedIntermittency.Separation
