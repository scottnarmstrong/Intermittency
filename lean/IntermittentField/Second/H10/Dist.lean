module

public import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Second.Frac.Energy

/-! # Distance to the boundary of the cube `D = cube 0 0`

`dist(x, Dᶜ) ≤ 1/2 − |x_i|` for `x ∈ D` and every coordinate `i` (move the `i`-th coordinate to the
face `x_i = ±1/2`). Used by `srh10_mem` (`sections/10-second.tex:89`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- For `x ∈ D = (−1/2, 1/2)^d` and each coordinate `i`, `dist(x, Dᶜ) ≤ 1/2 − |x_i|`. -/
theorem srh10_infDist_le {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) (i : Fin d) :
    Metric.infDist x (cube (0 : Vec d) 0)ᶜ ≤ 1 / 2 - |x i| := by
  classical
  have hxi := sofrac_mem_cube.1 hx i
  set s : ℝ := if 0 ≤ x i then 1 / 2 else -(1 / 2) with hs
  set y : Vec d := Function.update x i s with hy
  have hyD : y ∈ (cube (0 : Vec d) 0)ᶜ := by
    rw [Set.mem_compl_iff, sofrac_mem_cube]
    intro h
    have := h i
    simp only [hy, Function.update_self, hs] at this
    split_ifs at this <;> simp at this
  have h1 : dist x y ≤ 1 / 2 - |x i| := by
    have h0 : 0 ≤ 1 / 2 - |x i| := by linarith
    refine (dist_pi_le_iff h0).2 fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp only [hy, Function.update_self, hs, Real.dist_eq]
      have h2 := abs_lt.1 hxi
      split_ifs with h
      · rw [abs_of_nonneg h, abs_le]; constructor <;> linarith
      · rw [abs_of_neg (not_le.1 h), abs_le]; constructor <;> linarith
    · simp only [hy, Function.update_of_ne hj, dist_self]; exact h0
  exact (Metric.infDist_le_dist_of_mem hyD).trans h1

end

end IntermittentField
