module

public import AnomalousScaling.LocalStability.Whitney.Packing
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-!
# Volume of a Whitney layer

A concentric contraction of the entire patch lies inside a radius superlevel
set. The shell volume is bounded using the Jacobian of the contraction.
-/

public section

namespace AnomalousScaling.LocalStability.Whitney

open Homogenization Metric MeasureTheory Set
open scoped ENNReal NNReal Pointwise

noncomputable section

variable {d : ℕ} [NeZero d]

private theorem isOpen_patch (W : Set (Vec d)) (L : ℤ) : IsOpen (patch W L) := by
  apply isOpen_lt continuous_const
  apply LipschitzWith.continuous (K := (1 / 4 : ℝ≥0))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  exact (abs_patchRadius_sub_le W L x y).trans_eq (by norm_num; ring)

omit [NeZero d] in
private theorem grandchild_eq_ball (z : Vec d) (L : ℤ) :
    translateSet z (openCubeSet (originCube d L)) = ball z ((3 : ℝ) ^ L / 2) := by
  rw [← ball_cubeCenter_eq_openCubeSet]
  have hc : cubeCenter (originCube d L) = 0 := by
    funext i
    simp [cubeCenter, originCube]
  rw [hc, ← preimage_subRight_eq_translateSet]
  ext x
  change dist (x - z) 0 < cubeRadius (originCube d L) ↔ dist x z < (3 : ℝ) ^ L / 2
  rw [dist_zero_right, dist_eq_norm x z, cubeRadius, cubeScaleFactor_originCube]
  rw [show (1 / 2 : ℝ) * (3 : ℝ) ^ L = (3 : ℝ) ^ L / 2 by ring]

private theorem radius_contraction (z : Vec d) (L : ℤ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    {x : Vec d} (hx : x ∈ patch (translateSet z (openCubeSet (originCube d L))) L) :
    t * (3 : ℝ) ^ L <
      patchRadius (translateSet z (openCubeSet (originCube d L))) L
        ((1 - t) • (x - z) + z) := by
  let W := translateSet z (openCubeSet (originCube d L))
  let N := nearNeighbourhood W L
  let Z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 z
  let X : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos d)
  have hc : 0 < patchDelta d := by unfold patchDelta; positivity
  have ht0 : 0 < 1 - t := sub_pos.mpr ht'
  have hW : Convex ℝ (WithLp.toLp 2 '' W) := by
    change Convex ℝ ((WithLp.linearEquiv 2 ℝ (Vec d)).symm.toLinearMap '' W)
    apply Convex.linear_image
    dsimp [W]
    rw [grandchild_eq_ball]
    exact convex_ball _ _
  have hN : Convex ℝ N := hW.thickening _
  have hz : Z ∈ N := by
    have hzW : z ∈ W := by
      dsimp [W]
      rw [grandchild_eq_ball]
      exact mem_ball_self (by positivity)
    dsimp [N, nearNeighbourhood, Z]
    exact self_subset_thickening (by positivity : 0 < 2 * Real.sqrt d * (3 : ℝ) ^ L) _
      (Set.mem_image_of_mem _ hzW)
  have hx' : 0 < (3 : ℝ) ^ L - patchDelta d * infDist X N := hx
  have hdist : infDist X N < (3 : ℝ) ^ L / patchDelta d := by
    apply (lt_div_iff₀ hc).2
    rw [mul_comm]
    exact sub_pos.mp hx'
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff ⟨Z, hz⟩).mp hdist
  have hy' : (1 - t) • y + t • Z ∈ N :=
    hN hy hz ht0.le ht (by ring)
  have hle : infDist (WithLp.toLp 2 ((1 - t) • (x - z) + z)) N ≤
      (1 - t) * dist X y := by
    refine (infDist_le_dist_of_mem hy').trans_eq ?_
    have he : WithLp.toLp 2 ((1 - t) • (x - z) + z) = (1 - t) • X + t • Z := by
      rw [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_sub]
      change (1 - t) • (X - Z) + Z = (1 - t) • X + t • Z
      simp only [smul_sub, sub_smul, one_smul]
      abel
    rw [he, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
  have hmul := mul_lt_mul_of_pos_left
    (hle.trans_lt (mul_lt_mul_of_pos_left hxy ht0)) hc
  rw [mul_left_comm, mul_div_cancel₀ _ hc.ne'] at hmul
  change t * (3 : ℝ) ^ L <
    (3 : ℝ) ^ L - patchDelta d * infDist (WithLp.toLp 2 ((1 - t) • (x - z) + z)) N
  nlinarith only [hmul]

private theorem volume_real_layer (z : Vec d) (L : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    let W := translateSet z (openCubeSet (originCube d L))
    volume.real {x ∈ patch W L | patchRadius W L x < t * (3 : ℝ) ^ L} ≤
      (d : ℝ) * t * ((1 + 12 * Real.sqrt d) * (3 : ℝ) ^ L) ^ d := by
  intro W
  let P := patch W L
  let B := ball z ((1 / 2 + 6 * Real.sqrt d) * (3 : ℝ) ^ L)
  let A := {x ∈ P | patchRadius W L x < t * (3 : ℝ) ^ L}
  have hPB : P ⊆ B := patch_subset_grandchild_ball z L
  have hB : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hP := measure_ne_top_of_subset hPB hB
  have hBvol : volume.real B = ((1 + 12 * Real.sqrt d) * (3 : ℝ) ^ L) ^ d := by
    dsimp [B]
    rw [measureReal_def, Real.volume_pi_ball z (by positivity), ENNReal.toReal_ofReal (by positivity)]
    simp only [Fintype.card_fin]
    congr 1
    ring
  have hpos : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  change volume.real A ≤ _
  rw [← hBvol]
  by_cases ht' : t < 1
  · let T := translateSet z ((1 - t) • translateSet (-z) P)
    have hT : ∀ x ∈ T, t * (3 : ℝ) ^ L < patchRadius W L x := by
      rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      rw [← sub_eq_add_neg]
      exact radius_contraction z L ht ht' hy
    have hTP : T ⊆ P := fun x hx =>
      (mul_nonneg ht (zpow_pos (by norm_num) _).le).trans_lt (hT x hx)
    have hAT : A ⊆ P \ T := fun x hx => ⟨hx.1, fun h => (hT x h).not_gt hx.2⟩
    have hTo : IsOpen T := by
      unfold T
      rw [← preimage_subRight_eq_translateSet]
      apply IsOpen.preimage (continuous_id.sub continuous_const)
      apply IsOpen.smul₀ _ (sub_ne_zero.mpr ht'.ne')
      rw [← preimage_subRight_eq_translateSet]
      exact (isOpen_patch W L).preimage (continuous_id.sub continuous_const)
    have hTvol : volume.real T = (1 - t) ^ d * volume.real P := by
      dsimp only [T]
      rw [measureReal_def, volume_translateSet_eq, Measure.addHaar_smul_of_nonneg _ (by linarith),
        volume_translateSet_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]
      simp [measureReal_def]
    have hpow := one_add_mul_le_pow (a := -t) (by linarith : (-2 : ℝ) ≤ -t) d
    rw [← sub_eq_add_neg] at hpow
    calc
      _ ≤ volume.real (P \ T) :=
        ENNReal.toReal_mono (measure_ne_top_of_subset sdiff_subset hP) (measure_mono hAT)
      _ = (1 - (1 - t) ^ d) * volume.real P := by
        rw [measureReal_sdiff hTP hTo.measurableSet hP, hTvol]
        ring
      _ ≤ (d : ℝ) * t * volume.real P :=
        mul_le_mul_of_nonneg_right (by linarith only [hpow]) ENNReal.toReal_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hB (measure_mono hPB))
        (by positivity)
  · have hdt : 1 ≤ (d : ℝ) * t := by simpa using mul_le_mul hpos (le_of_not_gt ht') (by norm_num) (by norm_num)
    exact (ENNReal.toReal_mono hB (measure_mono (fun x hx => hPB hx.1))).trans
      (le_mul_of_one_le_left ENNReal.toReal_nonneg hdt)

/-- AZ Lemma l.loc.partition (d), summing the volumes over the scale layer. -/
theorem whitney_partition_d (d : ℕ) [NeZero d] :
    ∃ C : ℝ, ∀ (z : Vec d) (L l : ℤ),
      let W := translateSet z (openCubeSet (originCube d L))
      (∑' Q : {Q ∈ whitneyCubes W L | Q.scale = l}, ENNReal.ofReal (cubeVolume Q.1)) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (l - L) * volume.real W) := by
  refine ⟨13 * d * (1 + 12 * Real.sqrt d) ^ d, fun z L l => ?_⟩
  let W := translateSet z (openCubeSet (originCube d L))
  let t := 13 * (3 : ℝ) ^ (l - L)
  let A := {x ∈ patch W L | patchRadius W L x < t * (3 : ℝ) ^ L}
  have ht : 0 ≤ t := by positivity
  have hA := volume_real_layer z L ht
  have hsub {Q : TriadicCube d} (hQ : Q ∈ whitneyCubes W L) (hl : Q.scale = l) :
      cubeSet Q ⊆ A := by
    intro x hx
    refine ⟨cubeSet_subset_patch hQ hx, ?_⟩
    have hu := ((whitney_partition_b hQ).1 x
      (closedCube_subset_dilatedCube Q (by norm_num) (cubeSet_subset_closedBall Q hx))).2
    rw [hl] at hu
    change patchRadius W L x < t * (3 : ℝ) ^ L
    rw [show t * (3 : ℝ) ^ L = 13 * (3 : ℝ) ^ l by
      dsimp only [t]
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]]
    exact hu
  have hWvol : volume.real W = ((3 : ℝ) ^ L) ^ d := by
    dsimp only [W]
    rw [measureReal_def, volume_translateSet_eq, volume_openCubeSet_toReal, cubeVolume_eq_pow_scale]
    rfl
  change (∑' Q : {Q ∈ whitneyCubes W L | Q.scale = l}, ENNReal.ofReal (cubeVolume Q.1)) ≤ _
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  classical
  let F' := F.map (Function.Embedding.subtype (fun Q => Q ∈ whitneyCubes W L ∧ Q.scale = l))
  have hAS : volume A ≠ ⊤ :=
    measure_ne_top_of_subset (fun x hx => patch_subset_grandchild_ball z L hx.1) measure_ball_lt_top.ne
  have hsum := sum_whitney_volume_le (F := F') (S := A) (W := W) (L := L)
    (by rintro _ h; obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp h; exact Q.property.1) hAS
    (by rintro _ h; obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp h; exact hsub Q.property.1 Q.property.2)
  dsimp only [F'] at hsum
  rw [Finset.sum_map] at hsum
  rw [← ENNReal.ofReal_sum_of_nonneg (fun Q _ => cubeVolume_nonneg Q.1)]
  apply ENNReal.ofReal_le_ofReal (hsum.trans (hA.trans_eq ?_))
  rw [hWvol, mul_pow]
  dsimp [t]
  ring

end

end AnomalousScaling.LocalStability.Whitney
