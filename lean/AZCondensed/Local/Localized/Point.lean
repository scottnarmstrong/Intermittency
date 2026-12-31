module

public import AZCondensed.Prelim.Grid.Means
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section5.Support.SolutionSelector
import Mathlib.Analysis.SpecificLimits.Basic

/-! # From scaled oscillations to point values. -/

public section

open MeasureTheory Homogenization Filter Set
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section5.Support
open scoped ENNReal Topology

namespace AZCondensed.Local

variable {d : ℕ}

private theorem local_cube_eq_ball (x : Vec d) (j : ℤ) :
    cube x j = Metric.ball x ((3 : ℝ) ^ j / 2) := by
  ext y
  rw [Prelim.mem_cube_iff_coord, Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by positivity)]
  simp only [Pi.sub_apply, Real.norm_eq_abs, div_eq_mul_inv, mul_comm, one_mul]

theorem local_cube_subset_of_centre {z x : Vec d} {j K : ℤ}
    (hx : x ∈ cube z K) (hj : j ≤ K) : cube x j ⊆ cube z (K + 1) := by
  rw [local_cube_eq_ball] at hx
  rw [local_cube_eq_ball, local_cube_eq_ball]
  intro y hy
  rw [Metric.mem_ball] at hx hy ⊢
  rw [zpow_add_one₀ three_pos.ne']
  linarith only [dist_triangle y x z, hx, hy,
    zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hj, zpow_pos (show (0 : ℝ) < 3 by norm_num) K]

private theorem tendsto_local_cube_average (z x : Vec d) (K r : ℤ) (hr : r ≤ K)
    (hx : x ∈ cube z K) (u v : Vec d → ℝ)
    (hc : ContinuousOn v (cube z (K + 1))) (ha : v =ᵐ[volume.restrict (cube z (K + 1))] u) :
    Tendsto (fun n : ℕ ↦ volumeAverage (cube x (r - (n : ℤ))) u) atTop (𝓝 (v x)) := by
  have hx' : x ∈ cube z (K + 1) :=
    local_cube_subset_of_centre hx hr (by rw [local_cube_eq_ball]; exact Metric.mem_ball_self (by positivity))
  let R (n : ℕ) := (3 : ℝ) ^ (r - (n : ℤ)) / 2
  have hR : Tendsto R atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 3⁻¹ by norm_num) (show (3 : ℝ)⁻¹ < 1 by norm_num)).const_mul ((3 : ℝ) ^ r / 2)
    convert h using 1
    · ext n
      simp only [R, zpow_sub₀ (show (3 : ℝ) ≠ 0 by norm_num), zpow_natCast, inv_pow]
      ring
    · rw [mul_zero]
  have hl := tendsto_setAverage_ball_of_continuousOn (Model.cube_isDomain z (K + 1)).1 hc hx'
    (r := R) (fun n ↦ by dsimp [R]; positivity) hR
  apply hl.congr
  intro n
  rw [← local_cube_eq_ball x (r - (n : ℤ))]
  rw [setAverage_eq, smul_eq_mul, volumeAverage]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (local_cube_subset_of_centre hx (by omega)) ha)

private theorem local_telescope_bound {U : ℕ → ℝ} {a B : ℝ} (hB : 0 ≤ B)
    (hU : Tendsto U atTop (𝓝 a))
    (hstep : ∀ n : ℕ, |U (n + 1) - U n| ≤ B * (2 / 3 : ℝ) ^ n) :
    |a - U 0| ≤ 3 * B := by
  have h (n : ℕ) : |U n - U 0| ≤ 3 * B * (1 - (2 / 3 : ℝ) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ht := abs_sub_le (U (n + 1)) (U n) (U 0)
      rw [pow_succ]
      linarith only [ht, ih, hstep n]
  apply le_of_tendsto ((hU.sub_const (U 0)).abs)
  exact Eventually.of_forall fun n ↦ (h n).trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

private theorem local_scale_step {r K : ℤ} {β : ℝ} (hβ : β ≤ 1 / 2) (n : ℕ) :
    (3 : ℝ) ^ ((r : ℝ) - n + β * ((K : ℝ) - ((r : ℝ) - n))) ≤
      (3 : ℝ) ^ ((r : ℝ) + β * ((K : ℝ) - r)) * (2 / 3 : ℝ) ^ n := by
  have hq : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_eq_rpow]
    apply (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 three_pos)).2
    have hs : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
      exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith only [hs]
  calc
    _ ≤ (3 : ℝ) ^ ((r : ℝ) + β * ((K : ℝ) - r) + (-(1 / 2 : ℝ)) * n) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) n)]
    _ ≤ _ := by
      rw [Real.rpow_add three_pos, Real.rpow_mul three_pos.le, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg three_pos.le _) hq _) (by positivity)

private theorem local_scale_distance {r i K : ℤ} {β s : ℝ} (hβ : β ≤ 1 / 2)
    (hri : r ≤ i) (hs : (3 : ℝ) ^ (r - 1) < s) :
    (3 : ℝ) ^ ((r : ℝ) + β * ((K : ℝ) - r)) ≤
      2 * (3 : ℝ) ^ ((i : ℝ) / 2) * s ^ (1 / 2 : ℝ) *
        (3 : ℝ) ^ (β * ((K : ℝ) - i)) := by
  have hri' : (r : ℝ) ≤ i := by exact_mod_cast hri
  have he : (r : ℝ) + β * ((K : ℝ) - r) ≤
      (i : ℝ) / 2 + (((r : ℝ) - 1) / 2 + 1 / 2) + β * ((K : ℝ) - i) := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hβ) (sub_nonneg.2 hri')]
  have hroot : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hs0 : 0 ≤ s := (zpow_pos (show (0 : ℝ) < 3 by norm_num) _).le.trans hs.le
  have hrpow : (3 : ℝ) ^ (((r : ℝ) - 1) / 2) ≤ s ^ (1 / 2 : ℝ) := by
    rw [show ((r : ℝ) - 1) / 2 = ((r - 1 : ℤ) : ℝ) * (1 / 2 : ℝ) by push_cast; ring,
      Real.rpow_mul three_pos.le, Real.rpow_intCast]
    exact Real.rpow_le_rpow (by positivity) hs.le (by norm_num)
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) he).trans ?_
  rw [Real.rpow_add three_pos, Real.rpow_add three_pos, Real.rpow_add three_pos]
  calc
    _ ≤ (3 : ℝ) ^ ((i : ℝ) / 2) * (s ^ (1 / 2 : ℝ) * 2) *
        (3 : ℝ) ^ (β * ((K : ℝ) - i)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hrpow hroot (by positivity) (by positivity)) (by positivity)) (by positivity)
    _ = _ := by ring

/-- Telescoping triadic averages of a continuous representative turns the
scale-normalized oscillation bound into the scaled point estimate. -/
theorem localized_point_bound_from_oscillation (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (z : Vec d) (K : ℤ) (u v : Vec d → ℝ) (A β : ℝ), 0 ≤ A → β ≤ 1 / 2 →
    MemLp u 2 (volume.restrict (cube z (K + 1))) →
    ContinuousOn v (cube z (K + 1)) → v =ᵐ[volume.restrict (cube z (K + 1))] u →
    (∀ x ∈ cube z K, ∀ i : ℤ, i ≤ K →
      oscillationScaled i (cube x i) u ≤ A * (3 : ℝ) ^ (β * ((K : ℝ) - i))) →
    ∀ x ∈ cube z K, ∀ y ∈ cube z K, ∀ i : ℤ, i ≤ K → ‖x - y‖ ≤ (3 : ℝ) ^ i →
      (3 : ℝ) ^ (-(i : ℝ) / 2) * |v x - v y| ≤
        B * A * ‖x - y‖ ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (β * ((K : ℝ) - i)) := by
  obtain ⟨C, hC, hmean⟩ := Prelim.exists_mean_comparison_midpoint (d := d)
  let P := (3 : ℝ) ^ ((d : ℝ) / 2)
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨2 * (6 * P + 4 * C), by positivity, ?_⟩
  intro z K u v A β hA hβ hu hc hv hosc x hx y hy i hi hxy
  by_cases hxy' : x = y
  · subst y
    simp
  have hdist : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy')
  obtain ⟨l, hl⟩ := exists_mem_Ioc_zpow hdist (show (1 : ℝ) < 3 by norm_num)
  let r := l + 1
  have hrlo : (3 : ℝ) ^ (r - 1) < ‖x - y‖ := by simpa only [r, add_sub_cancel_right] using hl.1
  have hrhi : ‖x - y‖ ≤ (3 : ℝ) ^ r := hl.2
  have hri : r ≤ i := by
    by_contra! h
    exact (not_lt_of_ge hxy) ((zpow_le_zpow_right₀ (by norm_num) (show i ≤ r - 1 by omega)).trans_lt hrlo)
  let w := midpoint ℝ x y
  have hw : w ∈ cube z K := by
    rw [local_cube_eq_ball] at hx hy ⊢
    exact (convex_ball z _).midpoint_mem hx hy
  let S := (3 : ℝ) ^ ((r : ℝ) + β * ((K : ℝ) - r))
  have hS : 0 < S := by dsimp [S]; positivity
  have hpower : (3 : ℝ) ^ r * (3 : ℝ) ^ (β * ((K : ℝ) - r)) = S := by
    rw [← Real.rpow_intCast, ← Real.rpow_add three_pos]
  have htel (v₀ : Vec d) (hv₀ : v₀ ∈ cube z K) :
      |v v₀ - volumeAverage (cube v₀ r) u| ≤ 3 * (P * A * S) := by
    let U (n : ℕ) := volumeAverage (cube v₀ (r - (n : ℤ))) u
    have hlim := tendsto_local_cube_average z v₀ K r (hri.trans hi) hv₀ u v hc hv
    have h := local_telescope_bound (U := U) (by positivity : 0 ≤ P * A * S) hlim ?_
    · simpa only [U, Nat.cast_zero, sub_zero] using h
    · intro n
      let j : ℤ := r - (n : ℤ)
      have hj : j ≤ K := by omega
      have hsub : cube v₀ (j - 1) ⊆ cube v₀ j := by
        rw [local_cube_eq_ball, local_cube_eq_ball]
        exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
          (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
      have hV := (Prelim.cube_local_volume_comparison v₀ v₀ j (j - 1) hsub u
        (hu.mono_measure (Measure.restrict_mono (local_cube_subset_of_centre hv₀ hj) le_rfl))).2.2
      have hgap : (j : ℝ) - ((j - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
      rw [hgap, mul_one] at hV
      have hindex : r - ((n + 1 : ℕ) : ℤ) = j - 1 := by dsimp [j]; omega
      change |volumeAverage (cube v₀ (r - ((n + 1 : ℕ) : ℤ))) u -
        volumeAverage (cube v₀ j) u| ≤ _
      rw [hindex]
      refine hV.trans ((mul_le_mul_of_nonneg_left (hosc v₀ hv₀ j hj) (by positivity)).trans ?_)
      rw [show P * (3 : ℝ) ^ j * (A * (3 : ℝ) ^ (β * ((K : ℝ) - j))) =
        (P * A) * (3 : ℝ) ^ ((j : ℝ) + β * ((K : ℝ) - j)) by
          rw [← Real.rpow_intCast, Real.rpow_add three_pos]; ring]
      rw [mul_assoc (P * A) S]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hP.le hA)
      simpa only [j, Int.cast_sub, Int.cast_natCast] using local_scale_step (r := r) (K := K) hβ n
  have hmw (v₀ : Vec d) (hv₀ : v₀ ∈ ({x, y} : Set (Vec d))) (hvK : v₀ ∈ cube z K) :
      |volumeAverage (cube v₀ r) u - volumeAverage (cube w r) u| ≤ 2 * C * A * S := by
    refine (hmean z x y K i r u hu hx hy hi hdist hxy hri hrlo hrhi v₀ hv₀).trans ?_
    calc
      _ ≤ C * (3 : ℝ) ^ r * (A * (3 : ℝ) ^ (β * ((K : ℝ) - r)) +
          A * (3 : ℝ) ^ (β * ((K : ℝ) - r))) :=
        mul_le_mul_of_nonneg_left (add_le_add (hosc v₀ hvK r (hri.trans hi))
          (hosc w hw r (hri.trans hi))) (by positivity)
      _ = _ := by rw [← hpower]; ring
  have hxyS : |v x - v y| ≤ (6 * P + 4 * C) * A * S := by
    let m (v₀ : Vec d) := volumeAverage (cube v₀ r) u
    have h1 := htel x hx
    have h2 := htel y hy
    have h3 := hmw x (by simp) hx
    have h4 := hmw y (by simp) hy
    have h5 := abs_sub_le (v x) (m x) (v y)
    have h6 := abs_sub_le (m x) (m w) (v y)
    have h7 := abs_sub_le (m w) (m y) (v y)
    rw [abs_sub_comm (m w) (m y), abs_sub_comm (m y) (v y)] at h7
    change |v x - m x| ≤ _ at h1
    change |v y - m y| ≤ _ at h2
    change |m x - m w| ≤ _ at h3
    change |m y - m w| ≤ _ at h4
    linarith only [h1, h2, h3, h4, h5, h6, h7]
  refine (mul_le_mul_of_nonneg_left hxyS (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (local_scale_distance hβ hri hrlo) (by positivity))
    (by positivity)).trans_eq ?_
  rw [show (3 : ℝ) ^ (-(i : ℝ) / 2) *
      (((6 * P + 4 * C) * A) *
        (2 * (3 : ℝ) ^ ((i : ℝ) / 2) * ‖x - y‖ ^ (1 / 2 : ℝ) *
          (3 : ℝ) ^ (β * ((K : ℝ) - i)))) =
      ((3 : ℝ) ^ (-(i : ℝ) / 2) * (3 : ℝ) ^ ((i : ℝ) / 2)) *
        (2 * (6 * P + 4 * C) * A * ‖x - y‖ ^ (1 / 2 : ℝ) *
          (3 : ℝ) ^ (β * ((K : ℝ) - i))) by ring,
    ← Real.rpow_add three_pos, neg_div, neg_add_cancel, Real.rpow_zero, one_mul]

end AZCondensed.Local
