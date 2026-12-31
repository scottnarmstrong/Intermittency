module

public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Joining: a cube inside `(-1/4, 1/4)^d` has scale `≤ -1`
-/

public section

open AnomalousScaling Homogenization Homogenization.Book.Ch02

namespace IntermittentField

/-- A cube of scale `k` inside the box `(-1/4, 1/4)^d` has `k ≤ 0` (in fact `k ≤ -1`). -/
theorem exjwin_scale_le {d : ℕ} [NeZero d] {x : Vec d} {k : ℤ}
    (h : cube x k ⊆ Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4))) : k ≤ 0 := by
  by_contra hk
  have hk1 : (1 : ℤ) ≤ k := by omega
  have h3 : (3 : ℝ) ≤ 3 ^ k := by simpa using zpow_le_zpow_right₀ (a := (3 : ℝ)) (by norm_num) hk1
  set i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hmem : ∀ s : ℝ, |s| ≤ 1 → x + s • (Pi.single i 1 : Vec d) ∈ cube x k := fun s hs ↦ by
    rw [mem_cube_iff_norm_sub_lt]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have : ‖(Pi.single i 1 : Vec d)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_
      by_cases hj : j = i <;> simp [hj]
    nlinarith only [abs_nonneg s, this, h3, mul_le_mul hs this (norm_nonneg _) zero_le_one]
  have h1 := h (hmem 1 (by simp)) i (Set.mem_univ _)
  have h2 := h (hmem (-1) (by simp)) i (Set.mem_univ _)
  simp at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

end IntermittentField
