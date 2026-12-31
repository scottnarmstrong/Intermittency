module

public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
public import QuenchedIntermittency.Frozen.Defs.Separation_qigrowA_prefix

/-!
# The scales of the active shells

The indices in (e.sep.scales) and the setting of the proof of Proposition 10.3
(`08-separation.tex:57–77`).
-/

public section

namespace QuenchedIntermittency.Separation

/-- Adjacent active shells are exactly `Ds` scales apart. -/
theorem qigrowA_index_succ (n m Ls Ds j : ℤ) :
    qigrowA_index n m Ls Ds (j + 1) = qigrowA_index n m Ls Ds j + Ds := by
  unfold qigrowA_index
  ring

/-- The lowest observation shell starts in `[n,n+Ds)`, at least one shift is
active, and the final observation cube enlarged by two scales is `□_m`. -/
theorem qigrowA_endpoints {n m Ls Ds : ℤ} (hDs : 0 < Ds)
    (hdepth : Ls + 2 + Ds ≤ m - n) :
    1 ≤ qigrowA_count n m Ls Ds ∧
    n ≤ qigrowA_index n m Ls Ds 0 ∧ qigrowA_index n m Ls Ds 0 < n + Ds ∧
    qigrowA_index n m Ls Ds (qigrowA_count n m Ls Ds) + Ls + 2 = m := by
  refine ⟨(Int.le_ediv_iff_mul_le hDs).2 (by omega), ?_, ?_, ?_⟩
  · have h := Int.emod_nonneg (m - n - Ls - 2) hDs.ne'
    rw [Int.emod_def, mul_comm Ds] at h
    simpa only [qigrowA_index, sub_zero, qigrowA_count] using
      (show n ≤ m - 2 - Ls - (m - n - Ls - 2) / Ds * Ds by omega)
  · have h := Int.emod_lt_of_pos (m - n - Ls - 2) hDs
    rw [Int.emod_def, mul_comm Ds] at h
    simpa only [qigrowA_index, sub_zero, qigrowA_count] using
      (show m - 2 - Ls - (m - n - Ls - 2) / Ds * Ds < n + Ds by omega)
  · simp only [qigrowA_index, sub_self, zero_mul, sub_zero]
    omega

/-- The active shell indices increase in their step number. -/
theorem qigrowA_index_strictMono (n m Ls : ℤ) {Ds : ℤ} (hDs : 0 < Ds) :
    StrictMono (qigrowA_index n m Ls Ds) := by
  intro i j hij
  unfold qigrowA_index
  have h := Int.mul_lt_mul_of_pos_right (sub_lt_sub_left hij (qigrowA_count n m Ls Ds)) hDs
  omega

/-- The active prefix grows by one shell at a positive step. -/
theorem qigrowA_prefix_succ (n m Ls Ds : ℤ) {j : ℤ} (hj : 0 ≤ j) :
    qigrowA_prefix n m Ls Ds (j + 1) =
      insert (qigrowA_index n m Ls Ds (j + 1)) (qigrowA_prefix n m Ls Ds j) := by
  have h : Finset.Icc (1 : ℤ) (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [qigrowA_prefix, h, Finset.image_insert, qigrowA_prefix]

/-- At the intermediate scale `i_j = k_j + A₀`, all earlier shifts have
entered the prefix. In a gap ending at `k_j − J`, only earlier shifts can
have entered. -/
theorem qigrowA_gap_indices (n m Ls : ℤ) {Ds j A₀ J r : ℤ} (hDs : 0 < Ds)
    (hAJ : 0 < A₀ + J) (hL : A₀ ≤ Ls) (hJ : 0 < J)
    (hlo : qigrowA_index n m Ls Ds (j - 1) + Ls ≤ r)
    (hhi : r ≤ qigrowA_index n m Ls Ds j - J) :
    (∀ i ≤ j - 1, qigrowA_index n m Ls Ds i + A₀ ≤ r) ∧
      (∀ i ≥ j, r < qigrowA_index n m Ls Ds i ∧ r < qigrowA_index n m Ls Ds i + A₀) := by
  have hmono := (qigrowA_index_strictMono n m Ls hDs).monotone
  constructor
  · intro i hi
    have := hmono hi
    omega
  · intro i hi
    have := hmono hi
    omega

end QuenchedIntermittency.Separation
