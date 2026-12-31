module

public import AnomalousScaling.Root.Defs.Windows
import AnomalousScaling.Prelim.Shared.Subdivision
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-!
# The radius geometry of an unrotated window

AZ `sections/07-root.tex:33-35`: `ρ_c = 3^{c_G} + 16` and the neighbourhoods `N_a(V)`, with their use
by *The multifractal structure* (`14b-one.tex:317`): for a window `V = (1, y, l)` with centre `y`
within `3^{l-2}` of `z` in the maximum norm, the `√d 3^l`-enlargement of `N_{ρ_c+3}(V)` lies in the
cube `z + □_{l+j}` as soon as `½ 3^j ≥ 1 + (ρ_c + 4) √d`.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions.ShellField

namespace AnomalousScaling.Root

variable {d : ℕ}

/-- `ρ_c = 3^{c_G} + 16` (`07:33`). -/
theorem rhoC_eq (d : ℕ) : rhoC d = (3 : ℝ) ^ cG d + 16 := by
  unfold rhoC rho2
  ring

/-- *The multifractal structure*, `14b-one.tex:317`: every point at distance less than `√d 3^l` from
`N_{ρ_c+3}(V)` lies in `z + □_{l+j}` when `V` is unrotated with centre within `3^{l-2}` of `z` in
the maximum norm and `½ 3^j ≥ 1 + (ρ_c+4)√d`. -/
theorem Window.enlarged_nbhd_subset_cube (V : Window d) (hR : (V.rot : Mat d) = 1) {z : Vec d}
    (hz : ∀ i, |V.centre i - z i| ≤ (3 : ℝ) ^ (V.scale - 2)) {j : ℤ}
    (hj : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ j / 2) :
    {x | ∃ w ∈ V.nbhd (rhoC d + 3), vecNorm (x - w) < Real.sqrt d * (3 : ℝ) ^ V.scale} ⊆
      cube z (V.scale + j) := by
  rintro x ⟨w, ⟨q, ⟨p, hp, rfl⟩, hwq⟩, hxw⟩
  have h1p : matVecMul (1 : Mat d) p = p := funext fun i ↦ by
    simp [matVecMul, Matrix.one_apply, Finset.sum_ite_eq]
  rw [hR, h1p] at hwq
  refine rootNear_mem_cube_iff.2 fun i ↦ ?_
  have comp (v : Vec d) : |v i| ≤ vecNorm v :=
    (Real.norm_eq_abs (v i) ▸ norm_le_pi_norm v i).trans (norm_vec_le_vecNorm v)
  have h1 := rootNear_mem_cube_iff.1 hp i
  have h2 := (comp (w - p)).trans_lt hwq
  have h3 := (comp (x - w)).trans_lt hxw
  have h4 := hz i
  have hc : (0 : ℝ) < (3 : ℝ) ^ V.scale := zpow_pos three_pos _
  have h9 : (3 : ℝ) ^ (V.scale - 2) = (3 : ℝ) ^ V.scale / 9 := by
    rw [zpow_sub₀ three_ne_zero]
    norm_num
  have hs : (3 : ℝ) ^ (V.scale + j) / 2 = (3 : ℝ) ^ V.scale * ((3 : ℝ) ^ j / 2) := by
    rw [zpow_add₀ three_ne_zero]
    ring
  have hj' := mul_le_mul_of_nonneg_left hj hc.le
  have e : x i - z i = (x i - w i) + (w i - p i) + (p i - V.centre i) + (V.centre i - z i) := by
    ring
  rw [hs]
  have a1 := abs_add_le (x i - w i + (w i - p i) + (p i - V.centre i)) (V.centre i - z i)
  have a2 := abs_add_le (x i - w i + (w i - p i)) (p i - V.centre i)
  have a3 := abs_add_le (x i - w i) (w i - p i)
  simp only [Pi.sub_apply] at h2 h3
  rw [e]
  nlinarith only [a1, a2, a3, h1, h2, h3, h4, h9, hj', hc, Real.sqrt_nonneg (d : ℝ)]

end AnomalousScaling.Root
