module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice

/-! # The response levels adjacent to and below the matching cutoff -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Provider.Annular

namespace AnomalousScaling.Root

variable {d : ℕ}

private theorem rootCell_descendant {i k : ℤ} (hk : k ≤ i) (z : Fin d → ℤ) :
    (⟨k, z⟩ : TriadicCube d) ∈ descendantsAtScale (originCube d i) k ↔
      z ∈ cellIndex d k i := by
  exact ⟨fun h ↦ ((mem_descendantsAtScale_originCube_iff hk _).1 h).2,
    mem_descendantsAtScale_of_cellIndex hk⟩

/-- Subdivision of a rotated cube to scale k factors through its cubes of scale j. -/
theorem rootSubcube_factor {i j k : ℤ} (hk : k ≤ j) (hj : j ≤ i)
    (R : Mat d) (x : Vec d) (Q : Set (Vec d)) :
    Q ∈ triadicSubcubes R x i k ↔
      ∃ z ∈ cellIndex d j i,
        Q ∈ triadicSubcubes R (x + (3 : ℝ) ^ j • fun a ↦ (z a : ℝ)) j k := by
  let T (z : Fin d → ℤ) : TriadicCube d := ⟨j, z⟩
  let S (w : Fin d → ℤ) : TriadicCube d := ⟨k, w⟩
  let c (z : Fin d → ℤ) := descendantTranslationShift (j - k).toNat z
  have ht (z) : T z = translateCube z (originCube d j) := by
    simp [T, translateCube, originCube]
  have hx (z w : Fin d → ℤ) :
      x + (3 : ℝ) ^ k • (fun a ↦ ((c z + w) a : ℝ)) =
        (x + (3 : ℝ) ^ j • fun a ↦ (z a : ℝ)) + (3 : ℝ) ^ k • fun a ↦ (w a : ℝ) := by
    have hzpow : (3 : ℝ) ^ k * (3 : ℝ) ^ (j - k).toNat = (3 : ℝ) ^ j := by
      rw [← zpow_natCast, ← zpow_add₀ three_pos.ne', Int.toNat_of_nonneg (sub_nonneg.2 hk)]
      congr 1
      omega
    funext a
    simp only [c, descendantTranslationShift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [mul_add, ← mul_assoc, hzpow, add_assoc]
  have htrans (z w : Fin d → ℤ) : translateCube (c z) (S w) = S (c z + w) := by
    apply congrArg (fun v ↦ (⟨k, v⟩ : TriadicCube d))
    funext a
    exact add_comm _ _
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hW := (rootCell_descendant (hk.trans hj) w).2 hw
    rw [descendantsAtScale_eq_descendantsAtDepth _ (show k ≤ (originCube d i).scale from hk.trans hj),
      show ((originCube d i).scale - k).toNat = (i - j).toNat + (j - k).toNat by
        change (i - k).toNat = _; omega] at hW
    obtain ⟨⟨j', z⟩, hz, hWz⟩ :=
      exists_descendant_ancestor_at_depth (i - j).toNat (j - k).toNat hW
    have hj' : j' = j := by
      have h := scale_eq_sub_of_mem_descendantsAtDepth hz
      change j' = i - ((i - j).toNat : ℤ) at h
      omega
    subst j'
    have hz' : T z ∈ descendantsAtScale (originCube d i) j := by
      rwa [descendantsAtScale_eq_descendantsAtDepth _ (show j ≤ (originCube d i).scale from hj)]
    have hWz' : S w ∈ descendantsAtScale (T z) k := by
      rwa [descendantsAtScale_eq_descendantsAtDepth _ (show k ≤ (T z).scale from hk)]
    rw [ht, descendantsAtScale_translateCube _ _ (show k ≤ (originCube d j).scale from hk)]
      at hWz'
    obtain ⟨⟨k', v⟩, hv, heq⟩ := Finset.mem_image.1 hWz'
    have hk' : k' = k := ((mem_descendantsAtScale_originCube_iff hk _).1 hv).1
    subst k'
    change translateCube (c z) (S v) = S w at heq
    have hw' := congrArg TriadicCube.index ((htrans z v).symm.trans heq)
    change c z + v = w at hw'
    refine ⟨z, (rootCell_descendant hj z).1 hz', v, (rootCell_descendant hk v).1 hv, ?_⟩
    rw [← hw', hx]
  · rintro ⟨z, hz, w, hw, rfl⟩
    have hW : S (c z + w) ∈ descendantsAtScale (T z) k := by
      rw [ht, descendantsAtScale_translateCube _ _ (show k ≤ (originCube d j).scale from hk)]
      exact Finset.mem_image.2 ⟨S w, (rootCell_descendant hk w).2 hw, htrans z w⟩
    exact ⟨c z + w, (rootCell_descendant (hk.trans hj) _).1
      (mem_descendantsAtScale_trans ((rootCell_descendant hj z).2 hz) hW),
      congrArg (fun y ↦ rotCube R y k) (hx z w).symm⟩

private theorem rootSubcube_image (R : Mat d) (x : Vec d) (i j : ℤ) :
    triadicSubcubes R x i j = (fun z : Fin d → ℤ ↦ rotCube R
      (x + (3 : ℝ) ^ j • fun a ↦ (z a : ℝ)) j) '' cellIndex d j i := by
  ext Q
  simp only [triadicSubcubes, Set.mem_ofPred_eq, Set.mem_image, eq_comm]

/-- Below the matching cutoff, the oscillatory error on each matching cube bounds all its
descendant responses. Above it, subadditivity supplies the same bound without a factor. -/
theorem rootCoarseJ_level_le_matching [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {i j k : ℤ}
    (hj : j ≤ i) (hk : k ≤ i) {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube R x i) a)
    {s σ B : ℝ} (hs : 0 < s) (hσ : 0 < σ) (hB : 0 ≤ B)
    (hB' : ∀ z ∈ cellIndex d j i,
      homogErrorS s R (x + (3 : ℝ) ^ j • fun b ↦ (z b : ℝ)) j a σ ^ 2 ≤ B) :
    sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R x i k) ≤
      (3 : ℝ) ^ (2 * s * max 0 ((j : ℝ) - k)) * B := by
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨Q, hQ, rfl⟩
  rcases le_total k j with hkj | hjk
  · obtain ⟨z, hz, w, hw, rfl⟩ := (rootSubcube_factor hkj hj R x Q).1 hQ
    have ha' := perturb_elliptic_restrict ha (perturb_subcube_subset R x hj hz)
    have ha'' := perturb_elliptic_restrict ha' (perturb_subcube_subset R _ hkj hw)
    rw [max_eq_right (sub_nonneg.mpr (Int.cast_le.mpr hkj))]
    refine (coarseJ_le_homogErrorS_sq hR ha'' hs hσ).trans ?_
    have h := perturb_subcube_error_sq_le hR hkj hw ha' hs hσ
    rw [Int.cast_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hB' _ hz) (by positivity))
  · obtain ⟨z, hz, rfl⟩ := hQ
    let y := x + (3 : ℝ) ^ k • fun b ↦ (z b : ℝ)
    let T := triadicSubcubes R y k j
    let n := (k - j).toNat
    have hn : k - (n : ℤ) = j := by
      dsimp only [n]
      omega
    have ha' := perturb_elliptic_restrict ha (perturb_subcube_subset R x hk hz)
    have hmean := coarseJ_rotCube_le_average hR ha' hσ n
    change coarseJ (rotCube R y k) a σ ≤ _ at hmean
    rw [hn] at hmean
    rw [max_eq_left (sub_nonpos.mpr (Int.cast_le.mpr hjk)), mul_zero, Real.rpow_zero, one_mul]
    refine hmean.trans ((div_le_iff₀ (by positivity)).2 ?_)
    have hT : T = _ := rootSubcube_image R y k j
    have hfin : T.Finite := hT ▸ (finite_cellIndex_of_le hjk).image _
    have hle (P : Set (Vec d)) (hP : P ∈ T) : coarseJ P a σ ≤ B := by
      have hP' : P ∈ triadicSubcubes R x i j :=
        (rootSubcube_factor hjk hk R x P).2 ⟨z, hz, hP⟩
      obtain ⟨w, hw, rfl⟩ := hP'
      exact (coarseJ_le_homogErrorS_sq hR
        (perturb_elliptic_restrict ha (perturb_subcube_subset R x hj hw)) hs hσ).trans (hB' _ hw)
    have hcard : T.ncard ≤ 3 ^ (d * n) := by
      rw [hT]
      refine (Set.ncard_image_le (finite_cellIndex_of_le hjk)).trans_eq ?_
      rw [ncard_cellIndex_eq hjk, descendantsAtScale_eq_descendantsAtDepth _
        (show j ≤ (originCube d k).scale from hjk), descendantsAtDepth_card, ← pow_mul]
      rfl
    change (∑ᶠ P ∈ T, coarseJ P a σ) ≤ _
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    calc
      _ ≤ ∑ _ ∈ hfin.toFinset, B := Finset.sum_le_sum fun P hP ↦
        hle P (hfin.mem_toFinset.1 hP)
      _ = B * T.ncard := by rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin,
        mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hB

end AnomalousScaling.Root
