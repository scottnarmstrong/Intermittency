module

public import IntermittentField.Exponents.Replacement.Cover.Index
import Mathlib.Geometry.Manifold.PartitionOfUnity
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# A reference partition of unity for the gradient of the cutoff

For `x₀ = 0`, `i = 0`: smooth functions `ρ_k` supported in the cubes `T_k` of `𝒯` which add up to `1`
on the closed annulus `5/4 ≤ |y|_∞ ≤ 7/4` (every point of which lies in a cube of `𝒯`,
`sections/08-exponents.tex:104–106`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Set
open scoped Manifold

namespace IntermittentField

variable {d : ℕ}

/-- Every point with `5/4 ≤ |y|_∞ ≤ 7/4` lies in a cube of `𝒯` (at `x₀ = 0`, `i = 0`). -/
theorem exrepl_exists_cube {y : Vec d} (h1 : 5 / 4 ≤ ‖y‖) (h2 : ‖y‖ ≤ 7 / 4) :
    ∃ k ∈ exreplIdxFin d, y ∈ cube (exreplCentre 0 0 k) (0 - 2) := by
  refine ⟨fun a ↦ round (27 * y a), mem_exreplIdxFin.2 (mem_exreplIdx_iff.2 ⟨?_, fun a ↦ ?_⟩), ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, 5 / 4 ≤ |y a| := by
      by_contra hc
      push Not at hc
      exact absurd h1 (not_le.2 ((pi_norm_lt_iff (by norm_num)).2 fun a ↦ by
        rw [Real.norm_eq_abs]; exact hc a))
    refine ⟨a, ?_⟩
    have h := abs_sub_round (27 * y a)
    have : (27 : ℝ) ≤ |(round (27 * y a) : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (27 * y a) (round (27 * y a) : ℝ)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27)] at this
      linarith
    exact_mod_cast this
  · have h := abs_sub_round (27 * y a)
    have hy : |y a| ≤ 7 / 4 := by simpa using norm_le_pi_norm y a |>.trans h2
    have := abs_sub_abs_le_abs_sub (round (27 * y a) : ℝ) (27 * y a)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27), abs_sub_comm] at this
    have : (|round (27 * y a)| : ℝ) ≤ 54 := by
      linarith
    exact_mod_cast this
  · rw [mem_cube_iff_norm_sub_lt, pi_norm_lt_iff (by positivity)]
    intro a
    have h := abs_sub_round (27 * y a)
    simp only [exreplCentre, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      zero_add, Real.norm_eq_abs]
    rw [show y a - (3 : ℝ) ^ ((0 : ℤ) - 3) * (round (27 * y a) : ℝ) =
        (27 * y a - round (27 * y a)) / 27 by norm_num; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 27)]
    norm_num
    linarith

/-- The reference partition of unity: smooth `ρ_k`, `ρ_k = 0` for `k ∉ 𝒯`, `tsupport ρ_k ⊆ T_k`,
`∑ ρ_k = 1` on the annulus `5/4 ≤ |y|_∞ ≤ 7/4`. -/
theorem exrepl_exists_partition (d : ℕ) : ∃ ρ : (Fin d → ℤ) → Vec d → ℝ,
    (∀ k, ContDiff ℝ (⊤ : ℕ∞) (ρ k)) ∧
    (∀ k ∈ exreplIdxFin d, tsupport (ρ k) ⊆ cube (exreplCentre 0 0 k) (0 - 2)) ∧
    (∀ k ∉ exreplIdxFin d, ρ k = 0) ∧
    (∀ y : Vec d, 5 / 4 ≤ ‖y‖ → ‖y‖ ≤ 7 / 4 → ∑ k ∈ exreplIdxFin d, ρ k y = 1) := by
  classical
  let U : (Fin d → ℤ) → Set (Vec d) := fun k ↦
    if k ∈ exreplIdxFin d then cube (exreplCentre 0 0 k) (0 - 2) else ∅
  have hU : ∀ k, IsOpen (U k) := fun k ↦ by
    simp only [U]
    split_ifs
    · have : cube (exreplCentre 0 0 k) (0 - 2) = Metric.ball (exreplCentre 0 0 k) ((3 : ℝ) ^ ((0 : ℤ) - 2) / 2) := by
        ext y; rw [mem_cube_iff_norm_sub_lt, Metric.mem_ball, dist_eq_norm]
      rw [this]; exact Metric.isOpen_ball
    · exact isOpen_empty
  have hcl : IsClosed {y : Vec d | 5 / 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 7 / 4} :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hcov : {y : Vec d | 5 / 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 7 / 4} ⊆ ⋃ k, U k := fun y hy ↦ by
    obtain ⟨k, hk, hyk⟩ := exrepl_exists_cube hy.1 hy.2
    exact mem_iUnion.2 ⟨k, by simpa [U, hk] using hyk⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Vec d) hcl U hU hcov
  have hz : ∀ k ∉ exreplIdxFin d, (f k : Vec d → ℝ) = 0 := fun k hk ↦ by
    have := hf k
    simp only [U, hk, ite_false, subset_empty_iff, tsupport_eq_empty_iff] at this
    exact this
  refine ⟨fun k ↦ f k, fun k ↦ contMDiff_iff_contDiff.1 (f k).contMDiff, fun k hk ↦ ?_,
    hz, fun y h1 h2 ↦ ?_⟩
  · simpa [U, hk] using hf k
  · rw [← finsum_eq_sum_of_support_subset]
    · exact f.sum_eq_one ⟨h1, h2⟩
    · intro k hk
      by_contra hk'
      exact hk (by simp [hz k hk'])

end IntermittentField
