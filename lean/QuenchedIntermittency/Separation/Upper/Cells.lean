module

public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Inviscid.Limit.Holder
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Dimension.Cells
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Hölder bound for the inviscid cell matrices (`08-separation.tex:132`)

`𝔹^{(m,0)}_Q ξ = |Q|⁻¹ ∫_{∂Q} u⁰[ξ] n_Q dS` is, entrywise, the average over `Q` of the increments of `u⁰` across
two opposite faces at distance `3^n` (`IntermittentField.inviscidCellMatrix`).  If `u⁰[e_k]` is `α`-Hölder with
constant `K` on a ball containing `Q̄`, every entry is at most `K (3^n)^{α−1}`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Metric
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- Two points of the same coordinate line at coordinate distance `3^n` are at Euclidean distance `3^n`. -/
theorem qisepUp_euclideanDist_update (x : Vec d) (i : Fin d) (a b : ℝ) :
    euclideanDist (Function.update x i a) (Function.update x i b) = |a - b| := by
  have : Function.update x i a - Function.update x i b = Pi.single i (a - b) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h, Function.update_of_ne]
  rw [euclideanDist, this, euclideanNorm, ← Real.sqrt_sq_eq_abs]
  congr 1
  simp [vecNormSq, vecDot, Pi.single_apply, sq]

/-- The face increments of an `α`-Hölder function, averaged over the cube `c + □_n`, are at most
`K (3^n)^α`, when the closed ball of radius `3^n/2` about `c` lies in the ball where the Hölder bound holds. -/
theorem qisepUp_abs_volumeAverage_le {c : Vec d} {n : ℤ} {u : Vec d → ℝ} {K α : ℝ} {R : Set (Vec d)}
    (hc : closedBall c ((3 : ℝ) ^ n / 2) ⊆ R)
    (hH : ∀ x ∈ R, ∀ y ∈ R, |u x - u y| ≤ K * euclideanDist x y ^ α) (i : Fin d) :
    |volumeAverage (cube c n) fun x ↦
      u (Function.update x i (c i + (3 : ℝ) ^ n / 2)) - u (Function.update x i (c i - (3 : ℝ) ^ n / 2))| ≤
        K * ((3 : ℝ) ^ n) ^ α := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hcb : cube c n = ball c ((3 : ℝ) ^ n / 2) := IntermittentField.Dimension.cube_eq_ball c n
  have hlt : volume (cube c n) < ⊤ := hcb ▸ measure_ball_lt_top
  have hpos : 0 < volume.real (cube c n) :=
    ENNReal.toReal_pos (hcb ▸ (measure_ball_pos volume c (by positivity)).ne') hlt.ne
  have hpt : ∀ x ∈ cube c n, ∀ s : ℝ, |s| = (3 : ℝ) ^ n / 2 →
      Function.update x i (c i + s) ∈ R := fun x hx s hs ↦ by
    refine hc (mem_closedBall_iff_norm.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_))
    by_cases hj : j = i
    · subst hj; simp [hs]
    · simpa [Function.update_of_ne hj] using
        ((norm_le_pi_norm (x - c) j).trans (mem_cube_iff_norm_sub_lt.1 hx).le)
  have hB : ∀ x ∈ cube c n, ‖u (Function.update x i (c i + (3 : ℝ) ^ n / 2)) -
      u (Function.update x i (c i - (3 : ℝ) ^ n / 2))‖ ≤ K * ((3 : ℝ) ^ n) ^ α := fun x hx ↦ by
    have := hH _ (hpt x hx ((3 : ℝ) ^ n / 2) (by rw [abs_of_pos (by positivity)])) _
      (hpt x hx (-((3 : ℝ) ^ n / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]))
    rw [qisepUp_euclideanDist_update, show c i + (3 : ℝ) ^ n / 2 - (c i + -((3 : ℝ) ^ n / 2)) = (3 : ℝ) ^ n by
      ring, abs_of_pos h3, ← sub_eq_add_neg] at this
    rwa [Real.norm_eq_abs]
  have := norm_setIntegral_le_of_norm_le_const hlt hB
  rw [Real.norm_eq_abs] at this
  rw [volumeAverage, abs_mul, abs_of_pos (inv_pos.2 hpos : 0 < (volume (cube c n)).toReal⁻¹)]
  calc _ ≤ (volume.real (cube c n))⁻¹ * (K * ((3 : ℝ) ^ n) ^ α * volume.real (cube c n)) :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.2 hpos.le)
    _ = _ := by field_simp

end QuenchedIntermittency.Separation
