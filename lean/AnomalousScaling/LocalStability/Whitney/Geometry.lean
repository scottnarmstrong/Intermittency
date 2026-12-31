module

public import AnomalousScaling.LocalStability.Whitney.Patch
import Algsuperdiff.Section4.Provider.ExcessDecay.OffGridStabilityGrid
import Homogenization.Geometry.BoundaryLayer

/-!
# Maximal admissible cubes and bounds for the radius

The maximal-scale proof uses CoarseGraining's half-open cubes for point addresses.
-/

public section

namespace AnomalousScaling.LocalStability.Whitney

open Homogenization Metric MeasureTheory
open Algsuperdiff.Section4.Provider.ExcessDecay

noncomputable section

variable {d : ℕ} {W : Set (Vec d)} {L : ℤ}

private theorem side_pos (Q : TriadicCube d) : 0 < cubeScaleFactor Q :=
  zpow_pos (by norm_num) _

/-- The open unit dilation is the usual triadic cube domain. -/
theorem dilatedCube_one (Q : TriadicCube d) : dilatedCube 1 Q = openCubeSet Q := by
  rw [dilatedCube, one_mul, ball_cubeCenter_eq_openCubeSet]

theorem dilatedCube_mono (Q : TriadicCube d) {a b : ℝ} (hab : a ≤ b) :
    dilatedCube a Q ⊆ dilatedCube b Q :=
  ball_subset_ball (mul_le_mul_of_nonneg_right hab (cubeRadius_nonneg Q))

theorem closedCube_subset_dilatedCube (Q : TriadicCube d) {a : ℝ} (ha : 1 < a) :
    closedBall (cubeCenter Q) (cubeRadius Q) ⊆ dilatedCube a Q :=
  closedBall_subset_ball (by
    simpa only [one_mul] using (mul_lt_mul_of_pos_right ha (cubeRadius_pos Q)))

private theorem dist_parent_center_le (Q : TriadicCube d) :
    dist (cubeCenter Q) (cubeCenter (parentCube Q)) ≤ cubeScaleFactor Q := by
  rw [dist_pi_le_iff (side_pos Q).le]
  intro i
  have h : (-1 : ℤ) ≤ Q.index i - 3 * (parentCube Q).index i ∧
      Q.index i - 3 * (parentCube Q).index i ≤ 1 := by
    change (-1 : ℤ) ≤ Q.index i - 3 * ((Q.index i + 1) / 3) ∧
      Q.index i - 3 * ((Q.index i + 1) / 3) ≤ 1
    omega
  have h' : |(Q.index i : ℝ) - 3 * ((parentCube Q).index i : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  rw [Real.dist_eq]
  change |(Q.index i : ℝ) * cubeScaleFactor Q -
    ((parentCube Q).index i : ℝ) * cubeScaleFactor (parentCube Q)| ≤ _
  rw [cubeScaleFactor_parentCube,
    show ∀ p q s : ℝ, p * s - q * (3 * s) = (p - 3 * q) * s from fun p q s => by ring,
    abs_mul, abs_of_pos (side_pos Q)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h' (side_pos Q).le

/-- The cutoff on the Whitney scales in AZ 12:82. -/
theorem whitney_scale_le {Q : TriadicCube d} (hQ : Q ∈ whitneyCubes W L) :
    Q.scale ≤ L - 1 := by
  have h := (hQ.1 (cubeCenter Q) (mem_ball_self (mul_pos (by norm_num) (cubeRadius_pos Q)))).trans
    (patchRadius_le W L (cubeCenter Q))
  have hs := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp h
  omega

private theorem parent_not_admissible {Q : TriadicCube d} (hQ : Q ∈ whitneyCubes W L) :
    ¬ Admissible W L (parentCube Q) := by
  intro h
  have hs := hQ.2 _ h (cubeSet_subset_cubeSet_parentCube Q)
  rw [parentCube_scale] at hs
  omega

private theorem exists_admissible_address [NeZero d] {x : Vec d} (hx : x ∈ patch W L) :
    ∃ k : ℤ, Admissible W L (cubeAt k x) := by
  have hr : 0 < patchRadius W L x := hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < patchRadius W L x / 5 by positivity)
    (show (3 : ℝ)⁻¹ < 1 by norm_num)
  let k := -(n : ℤ)
  have hk : (3 : ℝ) ^ k < patchRadius W L x / 5 := by
    simpa only [k, zpow_neg, zpow_natCast, inv_pow] using hn
  refine ⟨k, ?_⟩
  intro y hy
  have hxQ := cubeSet_subset_closedBall _ (mem_cubeSet_cubeAt k x)
  have hyQ : dist y (cubeCenter (cubeAt k x)) < 5 * cubeRadius (cubeAt k x) := hy
  rw [mem_closedBall, cubeRadius, cubeScaleFactor_cubeAt] at hxQ
  rw [cubeRadius, cubeScaleFactor_cubeAt] at hyQ
  have hdist := dist_triangle_right x y (cubeCenter (cubeAt k x))
  have hrad := (abs_le.mp (abs_patchRadius_sub_le W L x y)).2
  change (3 : ℝ) ^ (k + 1) ≤ patchRadius W L y
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
  have hd : dist x y ≤ 3 * (3 : ℝ) ^ k := by
    calc
      _ ≤ dist x (cubeCenter (cubeAt k x)) + dist y (cubeCenter (cubeAt k x)) := hdist
      _ ≤ 1 / 2 * (3 : ℝ) ^ k + 5 * (1 / 2 * (3 : ℝ) ^ k) :=
        add_le_add hxQ hyQ.le
      _ = _ := by ring
  linarith only [hk, hd, hrad, zpow_pos (by norm_num : (0 : ℝ) < 3) k]

/-- Every patch point belongs to the half-open realization of a Whitney cube. -/
theorem exists_whitney_cube_mem [NeZero d] {x : Vec d} (hx : x ∈ patch W L) :
    ∃ Q ∈ whitneyCubes W L, x ∈ cubeSet Q := by
  have hbounded : ∃ b : ℤ, ∀ k : ℤ, Admissible W L (cubeAt k x) → k ≤ b := by
    refine ⟨L, fun k h => ?_⟩
    have hc : cubeCenter (cubeAt k x) ∈ dilatedCube 5 (cubeAt k x) :=
      mem_ball_self (mul_pos (by norm_num) (cubeRadius_pos _))
    have hr := (h _ hc).trans (patchRadius_le W L _)
    have hs := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp hr
    rw [cubeAt_scale] at hs
    omega
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd hbounded (exists_admissible_address hx)
  refine ⟨cubeAt k x, ⟨hk, fun R hR hsub => ?_⟩, mem_cubeSet_cubeAt k x⟩
  rw [eq_cubeAt_of_mem_cubeSet (hsub (mem_cubeSet_cubeAt k x))] at hR
  exact hmax _ hR

/-- The half-open Whitney cubes are pairwise disjoint. -/
theorem whitney_pairwise_disjoint :
    (whitneyCubes W L).PairwiseDisjoint cubeSet := by
  intro Q hQ R hR hne
  change Disjoint (cubeSet Q) (cubeSet R)
  rw [Set.disjoint_left]
  intro x hxQ hxR
  rcases le_total Q.scale R.scale with h | h
  · have hh := hQ.2 R hR.1 (cubeSet_subset_of_le_of_mem_of_mem h hxQ hxR)
    exact hne (eq_of_scale_eq_of_mem_of_mem (le_antisymm h hh) hxQ hxR)
  · have hh := hR.2 Q hQ.1 (cubeSet_subset_of_le_of_mem_of_mem h hxR hxQ)
    exact hne (eq_of_scale_eq_of_mem_of_mem (le_antisymm hh h) hxQ hxR)

theorem cubeSet_subset_patch {Q : TriadicCube d} (hQ : Q ∈ whitneyCubes W L) :
    cubeSet Q ⊆ patch W L := by
  intro x hx
  exact (zpow_pos (by norm_num) _).trans_le
    (hQ.1 x (closedCube_subset_dilatedCube Q (by norm_num) (cubeSet_subset_closedBall Q hx)))

private theorem radius_upper [NeZero d] {Q : TriadicCube d} (hQ : Q ∈ whitneyCubes W L)
    {a : ℝ} {x : Vec d} (hx : x ∈ dilatedCube a Q) :
    patchRadius W L x < (9 + (a + 17) / 8) * cubeScaleFactor Q := by
  have hbad := parent_not_admissible hQ
  unfold Admissible at hbad
  push Not at hbad
  obtain ⟨y, hy, hry⟩ := hbad
  have hy' : dist y (cubeCenter (parentCube Q)) < 5 * cubeRadius (parentCube Q) := hy
  have hx' : dist x (cubeCenter Q) < a * cubeRadius Q := hx
  rw [cubeRadius] at hx' hy'
  rw [cubeScaleFactor_parentCube] at hy'
  have hxy := (dist_triangle x (cubeCenter Q) y).trans
    (add_le_add_right (dist_triangle (cubeCenter Q) (cubeCenter (parentCube Q)) y) _)
  rw [dist_comm (cubeCenter (parentCube Q)) y] at hxy
  have hcen := dist_parent_center_le Q
  have hrad := (abs_le.mp (abs_patchRadius_sub_le W L x y)).2
  rw [parentCube_scale, show Q.scale + 1 + 1 = Q.scale + 2 by omega,
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)] at hry
  norm_num at hry
  change patchRadius W L y < cubeScaleFactor Q * 9 at hry
  rw [show (9 + (a + 17) / 8) * cubeScaleFactor Q =
    9 * cubeScaleFactor Q + a * ((1 / 2) * cubeScaleFactor Q) / 4 +
      17 * cubeScaleFactor Q / 8 by ring]
  linarith only [hx', hy', hxy, hcen, hrad, hry]

private theorem radius_lower [NeZero d] {Q : TriadicCube d} (hQ : Q ∈ whitneyCubes W L)
    {a : ℝ} (ha : 5 ≤ a) {x : Vec d} (hx : x ∈ dilatedCube a Q) :
    (3 - (a - 5) / 8) * cubeScaleFactor Q ≤ patchRadius W L x := by
  let c := cubeCenter Q
  let y := c + (5 / a : ℝ) • (x - c)
  have ha0 : 0 < a := by linarith
  have hcoef : 0 ≤ 1 - 5 / a := sub_nonneg.mpr ((div_le_iff₀ ha0).2 (by simpa))
  have hx' : ‖x - c‖ < a * cubeRadius Q := hx
  have hy : y ∈ dilatedCube 5 Q := by
    change dist y c < 5 * cubeRadius Q
    rw [dist_eq_norm, show y - c = (5 / a : ℝ) • (x - c) by simp [y],
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 5 / a)]
    calc
      _ < (5 / a) * (a * cubeRadius Q) := mul_lt_mul_of_pos_left hx' (by positivity)
      _ = _ := by field_simp
  have hxy : dist x y ≤ (a - 5) * cubeRadius Q := by
    rw [dist_eq_norm, show x - y = (1 - 5 / a : ℝ) • (x - c) by
      rw [sub_smul, one_smul, sub_sub],
      norm_smul, Real.norm_of_nonneg hcoef]
    calc
      _ ≤ (1 - 5 / a) * (a * cubeRadius Q) := mul_le_mul_of_nonneg_left hx'.le hcoef
      _ = _ := by field_simp
  have hrad := (abs_le.mp (abs_patchRadius_sub_le W L y x)).2
  rw [dist_comm y x] at hrad
  have had := hQ.1 y hy
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at had
  change cubeScaleFactor Q * 3 ≤ _ at had
  calc
    _ = 3 * cubeScaleFactor Q - (a - 5) * cubeRadius Q / 4 := by rw [cubeRadius]; ring
    _ ≤ _ := by linarith only [had, hrad, hxy]

/-- AZ Lemma l.loc.partition (b). -/
theorem whitney_partition_b [NeZero d] {Q : TriadicCube d} (hQ : Q ∈ whitneyCubes W L) :
    (∀ x ∈ dilatedCube 5 Q, (3 : ℝ) ^ (Q.scale + 1) ≤ patchRadius W L x ∧
      patchRadius W L x < 13 * (3 : ℝ) ^ Q.scale) ∧
    (∀ x ∈ dilatedCube 9 Q, (5 / 2 : ℝ) * 3 ^ Q.scale ≤ patchRadius W L x) ∧
    (∀ x ∈ dilatedCube 27 Q, (1 / 4 : ℝ) * 3 ^ Q.scale ≤ patchRadius W L x ∧
      patchRadius W L x < 16 * (3 : ℝ) ^ Q.scale) ∧
    (∀ x ∈ dilatedCube 81 Q, patchRadius W L x < 23 * (3 : ℝ) ^ Q.scale) ∧
    dilatedCube 27 Q ⊆ patch W L := by
  have hside := side_pos Q
  have hlower : ∀ x ∈ dilatedCube 27 Q, (1 / 4 : ℝ) * 3 ^ Q.scale ≤ patchRadius W L x := by
    intro x hx
    simpa only [cubeScaleFactor, show (3 : ℝ) - (27 - 5) / 8 = 1 / 4 by norm_num] using
      radius_lower hQ (by norm_num) hx
  refine ⟨fun x hx => ⟨hQ.1 x hx, ?_⟩, ?_, fun x hx => ⟨hlower x hx, ?_⟩, ?_, ?_⟩
  · have hu := radius_upper hQ hx
    change patchRadius W L x < 13 * cubeScaleFactor Q
    linarith only [hu, hside]
  · intro x hx
    simpa only [cubeScaleFactor, show (3 : ℝ) - (9 - 5) / 8 = 5 / 2 by norm_num] using
      radius_lower hQ (by norm_num) hx
  · have hu := radius_upper hQ hx
    change patchRadius W L x < 16 * cubeScaleFactor Q
    linarith only [hu, hside]
  · intro x hx
    have hu := radius_upper hQ hx
    change patchRadius W L x < 23 * cubeScaleFactor Q
    linarith only [hu, hside]
  · intro x hx
    exact (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hside).trans_le (hlower x hx)

end

end AnomalousScaling.LocalStability.Whitney
