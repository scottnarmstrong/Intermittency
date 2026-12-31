module

public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.cubeAverage
public import AnomalousScaling.Frozen.Defs.coeffField
import IntermittentField.Exponents.Conventions.FaceLe.Entry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# Joining, Step 1: the deterministic face bound (08:221, (e.ex.face))

For a window `w` with rotation `I` in `□_0` and the solution `u = u^ν_0[ξ]` with `|ξ| = 1`, every cell average of `∇u` is
at most `C_d 3^{-n}` in each coordinate (`exconv_cubeAverage_sub_le`), so `𝒞_w(∇u) ≤ (C_d 3^{-n})^p` with
`C_d = d (1 + 2d)` (`exjwin_face`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

theorem exjwin_face [NeZero d] {ν : ℝ} (hν : 0 < ν) {n : ℤ} {w : Window d} (hw : w.rot = 1)
    (hn : n + 2 ≤ w.scale) (hs0 : w.scale ≤ 0) (hsub : w.carrier ⊆ cube 0 0) {e' ξ : Vec d}
    (he : vecNorm e' = 1) (hξ : vecNorm ξ = 1) {p : ℝ} (hp : 0 ≤ p) (ω : ℤ → ShellField d) :
    windowCellMoment n e' p w (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
      (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) ξ 0) ≤
      (((d : ℝ) * (1 + 2 * d)) * (3 : ℝ) ^ (-n)) ^ p := by
  set B : ℝ := ((d : ℝ) * (1 + 2 * d)) * (3 : ℝ) ^ (-n) with hB
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (-n) := one_le_zpow₀ (by norm_num) (by omega)
  have hB0 : 0 ≤ B := by positivity
  have hrot : (w.rot : Mat d) = 1 := by rw [hw]; rfl
  have hcoord : ∀ (v : Vec d), vecNorm v = 1 → ∀ i, |v i| ≤ 1 := fun v hv i ↦
    (PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) i).trans (le_of_eq hv)
  have hterm : ∀ z ∈ cellIndex d n (w.scale - 2),
      |vecDot (matVecMul (w.rot : Mat d) e') (volumeAverageVec (rotCube (w.rot : Mat d)
        (w.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) (solutionGrad (cube 0 0) (cube_isDomain 0 0)
          (coeffField ν 0 ω) (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) ξ 0))| ^ p ≤
      B ^ p := fun z hz ↦ by
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp
    have hcell := (cell_subset_carrier hn hz).trans hsub
    rw [hrot, compare_rotCube_one] at hcell ⊢
    have hc : cube (w.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n ⊆ openCubeSet (originCube d 0) :=
      fun y hy ↦ by
      have h := hcell hy
      rw [mem_cube_iff_norm_sub_lt] at h
      rw [mem_openCubeSet_originCube_iff]
      intro j
      have h1 := abs_lt.1 (((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (y - 0) j)).trans_lt h)
      simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, zpow_zero] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
    set a := volumeAverageVec (cube (w.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) (solutionGrad (cube 0 0)
      (cube_isDomain 0 0) (coeffField ν 0 ω)
      (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) ξ 0) with ha
    have hai : ∀ i, |a i| ≤ (1 + 2 * d) * (3 : ℝ) ^ (-n) := fun i ↦ by
      have h := exconv_cubeAverage_sub_le hν (by omega : n ≤ 0) ω hc ξ i
      have hsum : ∑ j, |ξ j| ≤ d := (Finset.sum_le_sum fun j _ ↦ hcoord ξ hξ j).trans_eq (by simp)
      have e : (3 : ℝ) ^ (0 : ℤ) / 3 ^ n = 3 ^ (-n) := by rw [zpow_zero, one_div, zpow_neg]
      have h2 : 2 * ((∑ j, |ξ j|) * (3 : ℝ) ^ (0 : ℤ)) / 3 ^ n ≤ 2 * d * 3 ^ (-n) := by
        rw [show 2 * ((∑ j, |ξ j|) * (3 : ℝ) ^ (0 : ℤ)) / 3 ^ n = 2 * (∑ j, |ξ j|) * (3 ^ (0 : ℤ) / 3 ^ n)
          by ring, e]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have := abs_sub_abs_le_abs_sub (a i) (ξ i)
      have := hcoord ξ hξ i
      change |a i - ξ i| ≤ _ at h
      nlinarith only [h, h2, this, ‹|a i| - |ξ i| ≤ |a i - ξ i|›, h3]
    rw [show matVecMul (1 : Mat d) e' = e' from Matrix.one_mulVec e']
    unfold vecDot
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (b := ∑ _i : Fin d, (1 + 2 * d) * (3 : ℝ) ^ (-n)) ?_
    · rw [abs_mul]
      exact (mul_le_mul (hcoord e' he i) (hai i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simp [hB]
      nlinarith only [h3]
  unfold windowCellMoment
  have hfin := finite_cellIndex_window (d := d) (show n ≤ w.scale - 2 by omega)
  have hsum : (∑ᶠ z ∈ cellIndex d n (w.scale - 2), |vecDot (matVecMul (w.rot : Mat d) e')
      (volumeAverageVec (rotCube (w.rot : Mat d) (w.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n)
        (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
          (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) ξ 0))| ^ p) ≤
      (cellIndex d n (w.scale - 2)).ncard * B ^ p := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun z hz ↦ hterm z (hfin.mem_toFinset.1 hz)
  rcases Nat.eq_zero_or_pos (cellIndex d n (w.scale - 2)).ncard with h0 | h0
  · rw [h0]; simpa using Real.rpow_nonneg hB0 p
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    linarith only [hsum, mul_comm ((cellIndex d n (w.scale - 2)).ncard : ℝ) (B ^ p)]

end IntermittentField
