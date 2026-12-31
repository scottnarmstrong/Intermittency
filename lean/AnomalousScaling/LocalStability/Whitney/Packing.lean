module

public import AnomalousScaling.LocalStability.Whitney.Geometry
public import Homogenization.Geometry.Translation
import Mathlib.MeasureTheory.Measure.Real

/-!
# Packing of Whitney cubes

The radius bounds control the scale spread and the number of cubes covering
a point, and locate the near cubes at the top two scales.
-/

public section

namespace AnomalousScaling.LocalStability.Whitney

open Homogenization Metric MeasureTheory

noncomputable section

variable {d : ℕ} {W : Set (Vec d)} {L : ℤ}

private theorem side_pos (Q : TriadicCube d) : 0 < cubeScaleFactor Q :=
  zpow_pos (by norm_num) _

/-- Volume packing for finite subfamilies, using the disjoint half-open representatives. -/
theorem sum_whitney_volume_le {F : Finset (TriadicCube d)} {S : Set (Vec d)}
    (hF : ↑F ⊆ whitneyCubes W L) (hS : volume S ≠ ⊤)
    (hsub : ∀ Q ∈ F, cubeSet Q ⊆ S) :
    ∑ Q ∈ F, cubeVolume Q ≤ volume.real S := by
  have hd : (↑F : Set (TriadicCube d)).PairwiseDisjoint cubeSet :=
    fun _ hQ _ hR hne => whitney_pairwise_disjoint (hF hQ) (hF hR) hne
  calc
    _ = ∑ Q ∈ F, volume.real (cubeSet Q) := by
      simp only [MeasureTheory.measureReal_def, volume_cubeSet_toReal]
    _ = volume.real (⋃ Q ∈ F, cubeSet Q) :=
      (measureReal_biUnion_finset hd (fun Q _ => measurableSet_cubeSet Q)
        (fun Q _ => (volume_cubeSet_lt_top Q).ne)).symm
    _ ≤ _ := ENNReal.toReal_mono hS (measure_mono (Set.iUnion₂_subset hsub))

private theorem encard_le_of_finset_card_le {S : Set (TriadicCube d)} {N : ℕ}
    (h : ∀ F : Finset (TriadicCube d), ↑F ⊆ S → F.card ≤ N) : S.encard ≤ N := by
  by_contra! hN
  have hN' : (↑(N + 1) : ℕ∞) ≤ S.encard := by
    exact Order.add_one_le_of_lt hN
  obtain ⟨T, hTS, hcard⟩ := Set.exists_subset_encard_eq hN'
  have hfin := Set.finite_of_encard_eq_coe hcard
  have hle := h hfin.toFinset (by simpa only [Set.Finite.coe_toFinset] using hTS)
  have heq : hfin.toFinset.card = N + 1 := by
    exact_mod_cast (show (↑hfin.toFinset.card : ℕ∞) = ↑(N + 1) by
      rwa [← hfin.encard_eq_coe_toFinset_card])
  omega

private theorem whitney_encard_le {S : Set (TriadicCube d)} {x : Vec d} {r b : ℝ} {N : ℕ}
    (hS : S ⊆ whitneyCubes W L)
    (hvol : volume.real (ball x r) ≤ (N : ℝ) * b)
    (hbpos : 0 < b) (hsub : ∀ Q ∈ S, cubeSet Q ⊆ ball x r)
    (hlower : ∀ Q ∈ S, b ≤ cubeVolume Q) :
    S.encard ≤ N := by
  apply encard_le_of_finset_card_le
  intro F hF
  have hsum : (F.card : ℝ) * b ≤ ∑ Q ∈ F, cubeVolume Q := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (fun Q hQ => hlower Q (hF hQ))
  have hle := (hsum.trans (sum_whitney_volume_le (hF.trans hS) measure_ball_lt_top.ne
    (fun Q hQ => hsub Q (hF hQ)))).trans hvol
  exact_mod_cast (le_of_mul_le_mul_right hle hbpos)

private theorem volume_real_sup_ball (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = (2 * r) ^ d := by
  rw [measureReal_def, Real.volume_pi_ball x hr, ENNReal.toReal_ofReal (by positivity)]
  simp

/-- AZ Lemma l.loc.partition (c). -/
theorem whitney_partition_c (d : ℕ) [NeZero d] :
    ∃ C : ℕ, ∀ (W : Set (Vec d)) (L : ℤ),
      (∀ Q ∈ whitneyCubes W L, ∀ R ∈ whitneyCubes W L,
        (dilatedCube 27 Q ∩ dilatedCube 27 R).Nonempty → |Q.scale - R.scale| ≤ 3) ∧
      ∀ x, {Q ∈ whitneyCubes W L | x ∈ dilatedCube 27 Q}.encard ≤ C := by
  refine ⟨1792 ^ d, fun W L => ⟨?_, ?_⟩⟩
  · intro Q hQ R hR ⟨x, hxQ, hxR⟩
    have hq := (whitney_partition_b hQ).2.2.1 x hxQ
    have hr := (whitney_partition_b hR).2.2.1 x hxR
    have bound {l k : ℤ} (h : (1 / 4 : ℝ) * 3 ^ l < 16 * (3 : ℝ) ^ k) : l ≤ k + 3 := by
      by_contra! h'
      have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
        (show k + 4 ≤ l by omega)
      rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)] at hpow
      norm_num at hpow
      linarith only [h, hpow, zpow_pos (by norm_num : (0 : ℝ) < 3) k]
    rw [abs_le]
    have := bound (hq.1.trans_lt hr.2)
    have := bound (hr.1.trans_lt hq.2)
    omega
  · intro x
    let S := {Q ∈ whitneyCubes W L | x ∈ dilatedCube 27 Q}
    by_cases hS : S.Nonempty
    · obtain ⟨P, hP⟩ := hS
      have hp := (whitney_partition_b hP.1).2.2.1 x hP.2
      let r := patchRadius W L x
      have hr : 0 < r := (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (side_pos P)).trans_le hp.1
      refine whitney_encard_le (x := x) (r := 56 * r) (b := (r / 16) ^ d)
        (fun _ h => h.1) ?_ (by positivity) ?_ ?_
      · rw [volume_real_sup_ball x (by positivity), Nat.cast_pow, ← mul_pow]
        norm_num
        ring_nf
        exact le_rfl
      · intro Q hQ y hy
        have hqy := cubeSet_subset_closedBall Q hy
        have hqx : dist x (cubeCenter Q) < 27 * cubeRadius Q := hQ.2
        have h := dist_triangle_right y x (cubeCenter Q)
        have hs : (1 / 4 : ℝ) * cubeScaleFactor Q ≤ r :=
          ((whitney_partition_b hQ.1).2.2.1 x hQ.2).1
        change dist y x < 56 * r
        rw [mem_closedBall, cubeRadius] at hqy
        rw [cubeRadius] at hqx
        linarith only [hqy, hqx, h, hs]
      · intro Q hQ
        have hs : r < 16 * cubeScaleFactor Q :=
          ((whitney_partition_b hQ.1).2.2.1 x hQ.2).2
        rw [cubeVolume_eq_pow_scale]
        exact pow_le_pow_left₀ (by positivity) (show r / 16 ≤ cubeScaleFactor Q by linarith) _
    · change S.encard ≤ _
      rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.encard_empty]
      exact zero_le

private theorem near_scale_lower [NeZero d] {Q : TriadicCube d}
    (hQ : Q ∈ whitneyCubes W L) (hn : IsNear W L Q) : L - 2 ≤ Q.scale := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  have hpos : 0 < Real.sqrt (d : ℝ) * (3 : ℝ) ^ L :=
    mul_pos (Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos d)) (zpow_pos (by norm_num) _)
  have hN : WithLp.toLp 2 x ∈ nearNeighbourhood W L := by
    apply mem_thickening_iff.mpr
    refine ⟨WithLp.toLp 2 y, Set.mem_image_of_mem _ hy, ?_⟩
    linarith only [hpos, hxy]
  have hu := (whitney_partition_b hQ).2.2.2.1 x hx
  rw [patchRadius_eq_of_mem_nearNeighbourhood hN] at hu
  by_contra! h
  have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
    (show Q.scale + 3 ≤ L by omega)
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)] at hpow
  norm_num at hpow
  linarith only [hpow, hu, zpow_pos (by norm_num : (0 : ℝ) < 3) Q.scale]

private theorem isNear_of_five_inter [NeZero d] {Q : TriadicCube d}
    (h : (dilatedCube 5 Q ∩ W).Nonempty) : IsNear W L Q := by
  obtain ⟨x, hx, hxW⟩ := h
  refine ⟨x, dilatedCube_mono Q (by norm_num) hx, x, hxW, ?_⟩
  rw [dist_self]
  exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos d)) (zpow_pos (by norm_num) _)

/-- The patch around an off-grid grandchild lies in a bounded sup-norm ball. -/
theorem patch_subset_grandchild_ball [NeZero d] (z : Vec d) (L : ℤ) :
    patch (translateSet z (openCubeSet (originCube d L))) L ⊆
      ball z ((1 / 2 + 6 * Real.sqrt d) * (3 : ℝ) ^ L) := by
  intro x hx
  let W := translateSet z (openCubeSet (originCube d L))
  have hd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos d)
  have hden : 0 < 4 * Real.sqrt (d : ℝ) := by positivity
  have hr : 0 < patchRadius W L x := hx
  have hdN : infDist (WithLp.toLp 2 x) (nearNeighbourhood W L) <
      4 * Real.sqrt d * (3 : ℝ) ^ L := by
    unfold patchRadius patchDelta at hr
    rw [inv_mul_eq_div] at hr
    nlinarith only [(div_lt_iff₀ hden).mp (sub_pos.mp hr)]
  have hW : z ∈ W := by
    rw [show W = translateSet z (openCubeSet (originCube d L)) from rfl, translateSet]
    refine ⟨0, ?_, by simp⟩
    rw [mem_openCubeSet_originCube_iff]
    intro i
    exact ⟨mul_neg_of_neg_of_pos (by norm_num) (zpow_pos (by norm_num) _), by positivity⟩
  have hN : (nearNeighbourhood W L).Nonempty := by
    refine ⟨WithLp.toLp 2 z, ?_⟩
    unfold nearNeighbourhood
    exact self_subset_thickening (by positivity : 0 < 2 * Real.sqrt d * (3 : ℝ) ^ L) _
      (Set.mem_image_of_mem _ hW)
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hN).mp hdN
  obtain ⟨_, ⟨w, hw, rfl⟩, hyw⟩ := mem_thickening_iff.mp hy
  have hwz : dist w z < (3 : ℝ) ^ L / 2 := by
    obtain ⟨v, hv, rfl⟩ := hw
    rw [dist_eq_norm, add_sub_cancel_right]
    apply (pi_norm_lt_iff (by positivity : 0 < (3 : ℝ) ^ L / 2)).mpr
    intro i
    have hi := (mem_openCubeSet_originCube_iff.mp hv) i
    rw [Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  have hxw : dist x w ≤ dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 w) := by
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun i => PiLp.norm_apply_le (WithLp.toLp 2 (x - w)) i
  have he := dist_triangle (WithLp.toLp 2 x) y (WithLp.toLp 2 w)
  have hs := dist_triangle x w z
  change dist x z < _
  rw [add_mul]
  linarith only [hxy, hyw, hwz, hxw, he, hs]

/-- AZ Lemma l.loc.partition (e). -/
theorem whitney_partition_e (d : ℕ) [NeZero d] :
    ∃ C : ℕ, ∀ (z : Vec d) (L : ℤ),
      let W := translateSet z (openCubeSet (originCube d L))
      (∀ Q ∈ whitneyCubes W L, IsNear W L Q → L - 2 ≤ Q.scale) ∧
      {Q ∈ whitneyCubes W L | IsNear W L Q}.encard ≤ C ∧
      ∀ Q ∈ whitneyCubes W L, (dilatedCube 5 Q ∩ W).Nonempty → L - 2 ≤ Q.scale := by
  let A : ℝ := 9 * (1 + 12 * Real.sqrt d)
  refine ⟨⌈A⌉₊ ^ d, fun z L => ⟨fun _ hQ => near_scale_lower hQ, ?_,
    fun _ hQ h => near_scale_lower hQ (isNear_of_five_inter h)⟩⟩
  let W := translateSet z (openCubeSet (originCube d L))
  let s := (3 : ℝ) ^ (L - 2)
  have hs : 0 < s := zpow_pos (by norm_num) _
  have hs' : (3 : ℝ) ^ L = 9 * s := by
    rw [show L = L - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    change s * 3 ^ (2 : ℤ) = 9 * s
    ring_nf
  refine whitney_encard_le (x := z) (r := (1 / 2 + 6 * Real.sqrt d) * (3 : ℝ) ^ L)
    (b := s ^ d) (fun _ hQ => hQ.1) ?_ (by positivity)
    (fun _ hQ => (cubeSet_subset_patch hQ.1).trans (patch_subset_grandchild_ball z L)) ?_
  · rw [volume_real_sup_ball z (by positivity), Nat.cast_pow, ← mul_pow, hs']
    apply pow_le_pow_left₀ (by positivity)
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hs.le
    convert h using 1
    dsimp [A]
    ring
  · intro Q hQ
    rw [cubeVolume_eq_pow_scale]
    exact pow_le_pow_left₀ hs.le
      (zpow_le_zpow_right₀ (by norm_num) (near_scale_lower hQ.1 hQ.2)) _

end

end AnomalousScaling.LocalStability.Whitney
