module

public import AnomalousScaling.Prelim.HomogDet.Transport
public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice

/-!
# AZ's negative Besov seminorm and CoarseGraining's

`[F]_{B^{-s}_{2,2}(□_l)}` of AZ (`05:14`) is `3^{sl}` times the limit of CoarseGraining's
scale-normalized partial sums over the triadic descendants of `□_l`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- Averages over open and half-open triadic cubes agree. -/
theorem volumeAverageVec_openCubeSet_eq_cubeAverageVec (Q : TriadicCube d)
    (F : Vec d → Vec d) : volumeAverageVec (openCubeSet Q) F = cubeAverageVec Q F := by
  funext i
  change (volume (openCubeSet Q)).toReal⁻¹ * ∫ x in openCubeSet Q, F x i = _
  rw [cubeAverageVec, cubeAverage, volume_openCubeSet_toReal,
    volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]

/-- A triadic cube is the translate of the centred cube of its scale to its base point. -/
theorem openCubeSet_eq_cube (Q : TriadicCube d) :
    openCubeSet Q = cube ((3 : ℝ) ^ Q.scale • fun i ↦ (Q.index i : ℝ)) Q.scale := by
  rw [openCubeSet_eq_translateSet_originCube_of_triadicCube, cube]
  ext y
  rw [mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_eq_sub]
  have hs : triadicCubeShift Q = (3 : ℝ) ^ Q.scale • fun i ↦ (Q.index i : ℝ) :=
    funext fun i ↦ by simp [triadicCubeShift, cubeScaleFactor, mul_comm]
  rw [hs]

private theorem volumeAverageVec_cube_eq_cubeAverageVec (Q : TriadicCube d) (F : Vec d → Vec d) :
    volumeAverageVec (cube ((3 : ℝ) ^ Q.scale • fun i ↦ (Q.index i : ℝ)) Q.scale) F =
      cubeAverageVec Q F := by
  rw [← openCubeSet_eq_cube, volumeAverageVec_openCubeSet_eq_cubeAverageVec]

/-- The lattice cell `z` of scale `k` of `□_l` is a descendant of `□_l`. -/
theorem mem_descendantsAtScale_of_cellIndex {k l : ℤ} (hk : k ≤ l) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d k l) :
    (⟨k, z⟩ : TriadicCube d) ∈ descendantsAtScale (originCube d l) k :=
  (mem_descendantsAtScale_originCube_iff hk _).2 ⟨rfl, hz⟩

/-- There are finitely many lattice cells. -/
theorem finite_cellIndex_of_le {k l : ℤ} (hk : k ≤ l) : (cellIndex d k l).Finite := by
  refine Set.Finite.of_finite_image (f := fun z : Fin d → ℤ ↦ (⟨k, z⟩ : TriadicCube d))
    ((descendantsAtScale (originCube d l) k).finite_toSet.subset ?_)
    fun _ _ _ _ h ↦ congrArg TriadicCube.index h
  rintro _ ⟨z, hz, rfl⟩
  exact mem_descendantsAtScale_of_cellIndex hk hz

/-- Summing over the lattice cells of scale `k` of `□_l` is summing over its descendants. -/
theorem sum_descendantsAtScale_originCube {M : Type*} [AddCommMonoid M] {k l : ℤ} (hk : k ≤ l)
    (f : TriadicCube d → M) :
    ∑ Q ∈ descendantsAtScale (originCube d l) k, f Q = ∑ᶠ z ∈ cellIndex d k l, f ⟨k, z⟩ := by
  have hinj : Set.InjOn (fun z : Fin d → ℤ ↦ (⟨k, z⟩ : TriadicCube d)) (cellIndex d k l) :=
    fun _ _ _ _ h ↦ congrArg TriadicCube.index h
  have himg : (fun z : Fin d → ℤ ↦ (⟨k, z⟩ : TriadicCube d)) '' cellIndex d k l =
      ↑(descendantsAtScale (originCube d l) k) := by
    ext Q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_descendantsAtScale_of_cellIndex hk hz
    · intro hQ
      obtain ⟨rfl, hQ⟩ := (mem_descendantsAtScale_originCube_iff hk Q).1 hQ
      exact ⟨Q.index, hQ, rfl⟩
  rw [← finsum_mem_coe_finset, ← himg, finsum_mem_image hinj]

/-- There are as many lattice cells as descendants. -/
theorem ncard_cellIndex_eq {k l : ℤ} (hk : k ≤ l) :
    (cellIndex d k l).ncard = (descendantsAtScale (originCube d l) k).card := by
  have h := sum_descendantsAtScale_originCube (d := d) hk fun _ ↦ (1 : ℕ)
  have hfin := finite_cellIndex_of_le (d := d) hk
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h
  rw [Set.ncard_eq_toFinset_card _ hfin]
  simpa using h.symm

/-- The `n`th term of AZ's series is the depth-`n` average of CoarseGraining. -/
private theorem besovNegSeminorm_term (l : ℤ) (n : ℕ) (F : Vec d → Vec d) :
    (∑ᶠ z ∈ cellIndex d (l - n) l, ENNReal.ofReal (vecNormSq (volumeAverageVec
        (rotCube 1 (0 + (3 : ℝ) ^ (l - n) • fun i ↦ (z i : ℝ)) (l - n)) F))) /
      (cellIndex d (l - n) l).ncard =
      ENNReal.ofReal (cubeBesovNegativeVectorDepthAverage (originCube d l) F n) := by
  have hk : l - n ≤ l := by lia
  have hscale : (originCube d l).scale = l := rfl
  have hD : descendantsAtDepth (originCube d l) n =
      descendantsAtScale (originCube d l) (l - n) := by
    rw [descendantsAtScale_eq_descendantsAtDepth (originCube d l) (by rw [hscale]; exact hk),
      hscale]
    congr 1
    lia
  have hcard : (cellIndex d (l - n) l).ncard = (descendantsAtDepth (originCube d l) n).card := by
    rw [hD, ncard_cellIndex_eq hk]
  have hsum : (∑ᶠ z ∈ cellIndex d (l - n) l, ENNReal.ofReal (vecNormSq (volumeAverageVec
        (rotCube 1 (0 + (3 : ℝ) ^ (l - n) • fun i ↦ (z i : ℝ)) (l - n)) F))) =
      ∑ Q ∈ descendantsAtDepth (originCube d l) n,
        ENNReal.ofReal (vecNormSq (cubeAverageVec Q F)) := by
    rw [hD, sum_descendantsAtScale_originCube hk]
    refine finsum_mem_congr rfl fun z _ ↦ ?_
    have hone : ∀ w : Vec d, rotCube 1 w (l - n) = cube w (l - n) := fun w ↦ by
      have h : matVecMul (1 : Mat d) = id := funext fun v ↦ Matrix.one_mulVec v
      rw [rotCube, h, Set.image_id]
    rw [zero_add, hone, ← volumeAverageVec_cube_eq_cubeAverageVec]
  have hne : 0 < (descendantsAtDepth (originCube d l) n).card :=
    Finset.card_pos.2 (descendantsAtDepth_nonempty _ _)
  have hnn : ∀ Q : TriadicCube d, 0 ≤ vecNormSq (cubeAverageVec Q F) := fun Q ↦
    vecNormSq_nonneg _
  rw [hsum, hcard, cubeBesovNegativeVectorDepthAverage, descendantsAverage,
    ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hne), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun Q _ ↦ hnn Q, ENNReal.div_eq_inv_mul]

/-- AZ's series is `3^{2sl}` times the sum of CoarseGraining's squared depth seminorms. -/
private theorem besovNegSeminorm_eq_tsum (s : ℝ) (l : ℤ) (F : Vec d → Vec d) :
    besovNegSeminorm s 1 0 l F = (ENNReal.ofReal (((3 : ℝ) ^ (s * l)) ^ 2) *
      ∑' n, ENNReal.ofReal
        (cubeBesovNegativeVectorDepthSeminorm (originCube d l) s F n ^ 2)) ^ (1 / 2 : ℝ) := by
  have hterm : ∀ n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * ((l - n : ℤ) : ℝ))) *
        ENNReal.ofReal (cubeBesovNegativeVectorDepthAverage (originCube d l) F n) =
      ENNReal.ofReal (((3 : ℝ) ^ (s * l)) ^ 2) *
        ENNReal.ofReal (cubeBesovNegativeVectorDepthSeminorm (originCube d l) s F n ^ 2) := by
    intro n
    have hav : 0 ≤ cubeBesovNegativeVectorDepthAverage (originCube d l) F n :=
      descendantsAverage_nonneg _ _ _ fun Q _ ↦ vecNormSq_nonneg _
    have h0 : (0 : ℝ) < (3 : ℝ) ^ (2 * s * ((l - n : ℤ) : ℝ)) := Real.rpow_pos_of_pos three_pos _
    rw [← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    have h3n : (3 : ℝ) ^ (2 * s * ((l - n : ℤ) : ℝ)) =
        ((3 : ℝ) ^ (s * l)) ^ 2 * ((3 : ℝ) ^ (-s * (n : ℝ))) ^ 2 := by
      rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
        ← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    change _ = _ * ((3 : ℝ) ^ (-s * (n : ℝ)) *
      Real.sqrt (cubeBesovNegativeVectorDepthAverage (originCube d l) F n)) ^ 2
    rw [h3n, mul_pow, Real.sq_sqrt hav, mul_assoc]
  unfold besovNegSeminorm
  simp only [besovNegSeminorm_term, hterm]
  rw [ENNReal.tsum_mul_left]

private theorem rpow_half_ofReal_sq_mul_sq {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B) :
    (ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (B ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (c * B) := by
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (mul_nonneg hc hB)]

/-- A bound `B` on CoarseGraining's partial sums of `3^{-sl}[F]_{B^{-s}_{2,2}(□_l)}` bounds
AZ's seminorm by `3^{sl} B`. -/
theorem besovNegSeminorm_le_of_partial_le (s : ℝ) (l : ℤ) (F : Vec d → Vec d) {B : ℝ}
    (hB : ∀ N, cubeBesovNegativeVectorPartialSeminormTwo (originCube d l) s N F ≤ B) :
    besovNegSeminorm s 1 0 l F ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * l) * B) := by
  have hB0 : 0 ≤ B := le_trans (Real.sqrt_nonneg _) (hB 0)
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (s * l) := Real.rpow_nonneg three_pos.le _
  have hsum : ∑' n, ENNReal.ofReal
      (cubeBesovNegativeVectorDepthSeminorm (originCube d l) s F n ^ 2) ≤
      ENNReal.ofReal (B ^ 2) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono N.le_succ)
      fun _ _ _ ↦ sq_nonneg _) ?_
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hB N) 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
  rw [besovNegSeminorm_eq_tsum, ← rpow_half_ofReal_sq_mul_sq h3 hB0]
  exact ENNReal.rpow_le_rpow (mul_le_mul_right hsum _) (by norm_num)

/-- Every partial sum of CoarseGraining is at most `3^{-sl}[F]_{B^{-s}_{2,2}(□_l)}`. -/
theorem ofReal_partial_le_besovNegSeminorm (s : ℝ) (l : ℤ) (F : Vec d → Vec d) (N : ℕ) :
    ENNReal.ofReal ((3 : ℝ) ^ (s * l) *
        cubeBesovNegativeVectorPartialSeminormTwo (originCube d l) s N F) ≤
      besovNegSeminorm s 1 0 l F := by
  rw [besovNegSeminorm_eq_tsum, ← rpow_half_ofReal_sq_mul_sq
    (Real.rpow_nonneg three_pos.le _) (show 0 ≤ cubeBesovNegativeVectorPartialSeminormTwo
      (originCube d l) s N F from Real.sqrt_nonneg _)]
  refine ENNReal.rpow_le_rpow (mul_le_mul_right ?_ _) (by norm_num)
  unfold cubeBesovNegativeVectorPartialSeminormTwo
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ENNReal.sum_le_tsum _

end AnomalousScaling
