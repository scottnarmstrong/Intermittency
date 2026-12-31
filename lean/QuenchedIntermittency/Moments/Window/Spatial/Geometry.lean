module

public import IntermittentField.Exponents.Maximal.Geometry
public import IntermittentField.Exponents.Replacement.Cover.Index
import IntermittentField.Exponents.Dimension.Cells
import AnomalousScaling.Weighted.Defs.Window
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Geometry of the replacement windows

The replacement cube separates the local window from the conditioning exterior,
and the enlarged cubes for distinct windows are disjoint (03-moments.tex:94).
-/

public section

open Homogenization Homogenization.Book.Ch02
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField

namespace QuenchedIntermittency.Moments

/-- The window closure is local, with a full dependence radius between the local set and the exterior. -/
theorem qiwinB6_window_geometry {d : ℕ} [NeZero d] {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2)
    (w : Window d) (hw : w.rot = 1) (z : Vec d)
    (hz : ‖w.centre - z‖ ≤ (3 : ℝ) ^ w.scale / 2) :
    closure w.carrier ⊆ w.nbhd (rhoC d + 3) ∧
    w.nbhd (rhoC d + 3) ⊆ cube z (w.scale + jd) ∧
    ∀ y ∈ w.nbhd (rhoC d + 3), ∀ x ∈ (cube z (w.scale + jd))ᶜ,
      Real.sqrt d * (3 : ℝ) ^ w.scale ≤ vecNorm (y - x) := by
  have hρ : 1 ≤ rhoC d + 3 := by unfold rhoC rho2; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (cG d)]
  let R : ℝ := 3 ^ w.scale
  have hR : 0 < R := zpow_pos (by norm_num) _
  have hsize : (1 + (rhoC d + 4) * Real.sqrt d) * R ≤ (3 : ℝ) ^ (w.scale + jd) / 2 := by
    rw [zpow_add₀ (by norm_num), zpow_natCast, mul_div_assoc]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hjd hR.le
  have hnear (y : Vec d) (hy : y ∈ w.nbhd (rhoC d + 3)) :
      ‖y - z‖ + Real.sqrt d * R < (3 : ℝ) ^ (w.scale + jd) / 2 := by
    obtain ⟨v, hv, hdist⟩ := hy
    rw [exmax_carrier_of_rot_one hw, mem_cube_iff_norm_sub_lt] at hv
    have hdist' : vecNorm (y - v) < (rhoC d + 3) * Real.sqrt d * R := hdist
    exact (show ‖y - z‖ + Real.sqrt d * R < (1 + (rhoC d + 4) * Real.sqrt d) * R by
      linarith only [norm_sub_le_norm_sub_add_norm_sub y v w.centre,
        norm_sub_le_norm_sub_add_norm_sub y w.centre z,
        exmax_norm_le_vecNorm (y - v), hv, hz, hdist']).trans_le hsize
  refine ⟨(closure_carrier_subset_nbhd_one w).trans (w.nbhd_mono hρ), ?_, ?_⟩
  · intro y hy
    rw [mem_cube_iff_norm_sub_lt]
    exact (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) hR.le)).trans_lt (hnear y hy)
  · intro y hy x hx
    rw [Set.mem_compl_iff, mem_cube_iff_norm_sub_lt, not_lt] at hx
    have htriangle := norm_sub_le_norm_sub_add_norm_sub x y z
    rw [norm_sub_rev x y] at htriangle
    linarith only [hnear y hy, hx, htriangle, exmax_norm_le_vecNorm (y - x)]

/-- Separation of the window centres implies disjointness even after enlarging the replacement cubes. -/
theorem qiwinB6_disjoint_enlarged {d : ℕ} {l : ℤ} {jd : ℕ} {w₁ w₂ z₁ z₂ : Vec d}
    (h₁ : ‖w₁ - z₁‖ ≤ (3 : ℝ) ^ l / 2) (h₂ : ‖w₂ - z₂‖ ≤ (3 : ℝ) ^ l / 2)
    (hsep : (3 : ℝ) ^ (l + jd + 5) < ‖w₁ - w₂‖) :
    Disjoint (cube z₁ (l + jd + 4)) (cube z₂ (l + jd + 4)) := by
  refine Set.disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
  rw [mem_cube_iff_norm_sub_lt] at hy₁ hy₂
  have ha := norm_sub_le_norm_sub_add_norm_sub w₁ z₁ w₂
  have hb := norm_sub_le_norm_sub_add_norm_sub z₁ y w₂
  have hc := norm_sub_le_norm_sub_add_norm_sub y z₂ w₂
  rw [norm_sub_rev z₁ y] at hb
  rw [norm_sub_rev z₂ w₂] at hc
  rw [show l + (jd : ℤ) + 5 = (l + jd + 4) + 1 by omega,
    zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at hsep
  have hscale : (3 : ℝ) ^ l ≤ (3 : ℝ) ^ (l + jd + 4) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith only [ha, hb, hc, h₁, h₂, hy₁, hy₂, hsep, hscale,
    zpow_pos (by norm_num : (0 : ℝ) < 3) (l + jd + 4)]

/-- The boundary of every covering cube still lies in the open replacement annulus. -/
theorem qiwinB6_closure_annulus {d : ℕ} (x : Vec d) (i : ℤ) {k : Fin d → ℤ}
    (hk : k ∈ exreplIdx d) :
    closure (cube (exreplCentre x i k) (i - 2)) ⊆ exreplAnnulus x i := by
  intro y hy
  by_cases hy' : y ∈ cube (exreplCentre x i k) (i - 2)
  · exact exreplCube_subset_annulus x i hk hy'
  rw [Dimension.closure_cube_eq, mem_closedBall_iff_norm] at hy
  obtain ⟨hlo, hhi⟩ := hk
  have hs : (3 : ℝ) ^ (i - 2) = 3 ^ i / 9 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have hs' : (3 : ℝ) ^ (i - 3) = 3 ^ i / 27 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have hc : ‖exreplCentre x i k - x‖ = 3 ^ i / 27 * ‖(fun a ↦ (k a : ℝ) : Vec d)‖ := by
    rw [exreplCentre, add_sub_cancel_left, norm_smul, hs', Real.norm_of_nonneg (by positivity)]
  have hu := norm_sub_le_norm_sub_add_norm_sub y (exreplCentre x i k) x
  have hl := norm_sub_le_norm_sub_add_norm_sub (exreplCentre x i k) y x
  rw [norm_sub_rev (exreplCentre x i k) y, hc] at hl
  rw [hc] at hu
  rw [hs] at hy
  have hpos : (0 : ℝ) < 3 ^ i := zpow_pos (by norm_num) _
  exact ⟨by linarith only [hl, hy, hpos, mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (3 : ℝ) ^ i / 27)],
    by linarith only [hu, hy, hpos, mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ (3 : ℝ) ^ i / 27)]⟩

end QuenchedIntermittency.Moments
