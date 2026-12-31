module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.triadicSubcubes
public import Homogenization.CoarseGraining.Definitions
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import AnomalousScaling.Prelim.Defs.Rotation
import AnomalousScaling.Prelim.HomogDet.Besov
import Homogenization.Geometry.CubeMeasure
import Homogenization.Geometry.TriadicPartition

/-!
# The cell partition

For `n ≤ k` the open cells `y + □_n`, `y ∈ 3^nℤ^d ∩ □_k`, are pairwise disjoint subcubes of `□_k`
which cover it up to a null set (AZ `01:88`), and the same holds for the triadic subcubes `𝒬_j(Q)`
of a rotated cube `Q` (AZ `05:8`). Consequently the average over `x + □_k` is the average over the
cells of the averages over each cell (`Q_V = ⨍_y Q_{V,y}`, AZ `03:49`).
-/

public section

open MeasureTheory Homogenization
open scoped Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- The partition of the centred cube, from CoarseGraining's triadic descendants. -/
private theorem cellPartition_origin {n k : ℤ} (hk : n ≤ k) :
    (cellIndex d n k).PairwiseDisjoint (fun y ↦ cube ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n) ∧
      (∀ y ∈ cellIndex d n k, cube ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n ⊆ cube 0 k) ∧
      cube (0 : Vec d) k =ᵐ[volume]
        ⋃ y ∈ cellIndex d n k, cube ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n := by
  have hcell (y : Fin d → ℤ) :
      cube ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n = openCubeSet (⟨n, y⟩ : TriadicCube d) :=
    (openCubeSet_eq_cube ⟨n, y⟩).symm
  have h0 : cube (0 : Vec d) k = openCubeSet (originCube d k) := zero_vadd _ _
  have hmem {y : Fin d → ℤ} (hy : y ∈ cellIndex d n k) := mem_descendantsAtScale_of_cellIndex hk hy
  have hn : n ≤ (originCube d k).scale := hk
  simp only [hcell, h0]
  refine ⟨fun y hy z hz hyz ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · exact (pairwiseDisjoint_descendantsAtScale _ hn (hmem hy) (hmem hz)
      fun h ↦ hyz (congrArg TriadicCube.index h)).mono
        (openCubeSet_subset_cubeSet _) (openCubeSet_subset_cubeSet _)
  · have h := hmem hy
    rw [descendantsAtScale_eq_descendantsAtDepth _ hn] at h
    exact openCubeSet_subset_of_mem_descendantsAtDepth h
  · have hunion : (⋃ y ∈ cellIndex d n k, cubeSet (⟨n, y⟩ : TriadicCube d)) =
        cubeSet (originCube d k) := by
      rw [cubeSet_eq_iUnion_descendantsAtScale _ hn]
      refine subset_antisymm (Set.iUnion₂_subset fun y hy ↦ ?_) (Set.iUnion₂_subset fun Q hQ ↦ ?_)
      · exact Set.subset_biUnion_of_mem (u := cubeSet) (hmem hy)
      · obtain ⟨rfl, hQ'⟩ :=
          (Algsuperdiff.Section4.Provider.Annular.mem_descendantsAtScale_originCube_iff hk Q).1 hQ
        exact Set.subset_biUnion_of_mem
          (u := fun y ↦ cubeSet (⟨Q.scale, y⟩ : TriadicCube d)) hQ'
    refine (cubeSet_ae_eq_openCubeSet (originCube d k)).symm.trans ?_
    rw [← hunion]
    exact (finite_cellIndex_of_le hk).eventuallyEqSet_iUnion
      fun y _ ↦ cubeSet_ae_eq_openCubeSet _

/-- **The cell partition** (AZ `01:88`): for `n ≤ k` the cells `x + y + □_n`,
`y ∈ 3^nℤ^d ∩ □_k`, are pairwise disjoint, lie in `x + □_k` and cover it up to a null set. -/
theorem cube_cellPartition {n k : ℤ} (hk : n ≤ k) (x : Vec d) :
    (cellIndex d n k).PairwiseDisjoint
        (fun y ↦ cube (x + (3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n) ∧
      (∀ y ∈ cellIndex d n k, cube (x + (3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n ⊆ cube x k) ∧
      cube x k =ᵐ[volume]
        ⋃ y ∈ cellIndex d n k, cube (x + (3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n := by
  obtain ⟨hdisj, hsub, hae⟩ := cellPartition_origin (d := d) hk
  have htr (w : Vec d) (l : ℤ) : cube (x + w) l = x +ᵥ cube w l := by
    simp only [cube, ← vadd_vadd]
  have hx : cube x k = x +ᵥ cube 0 k := by rw [← htr, add_zero]
  simp only [htr, hx]
  refine ⟨fun y hy z hz hyz ↦ ?_, fun y hy ↦ Set.vadd_set_mono (hsub y hy), ?_⟩
  · exact (Set.disjoint_image_iff (add_right_injective x)).2 (hdisj hy hz hyz)
  · simp only [← Set.preimage_vadd_neg, ← Set.preimage_iUnion₂]
    exact (measurePreserving_vadd (-x) volume).quasiMeasurePreserving.preimage_ae_eq hae

/-- **Averaging over the cells** (AZ `03:49`): the average over `x + □_k` of an integrable `f` is
the average over `y ∈ 3^nℤ^d ∩ □_k` of its averages over the cells `x + y + □_n`. -/
theorem volumeAverage_cube_eq_cellAvg {n k : ℤ} (hk : n ≤ k) (x : Vec d) {f : Vec d → ℝ}
    (hf : IntegrableOn f (cube x k)) :
    volumeAverage (cube x k) f = cellAvg (cellIndex d n k) fun y ↦
      volumeAverage (cube (x + (3 : ℝ) ^ n • fun i ↦ (y.1 i : ℝ)) n) f := by
  obtain ⟨hdisj, hsub, hae⟩ := cube_cellPartition hk x
  have := (finite_cellIndex_of_le (d := d) hk).fintype
  have hsplit {g : Vec d → ℝ} (hg : IntegrableOn g (cube x k)) :
      ∫ w in cube x k, g w =
        ∑ y : cellIndex d n k, ∫ w in cube (x + (3 : ℝ) ^ n • fun i ↦ (y.1 i : ℝ)) n, g w := by
    rw [setIntegral_congr_set hae, Set.biUnion_eq_iUnion]
    refine integral_iUnion_fintype
      (s := fun y : cellIndex d n k ↦ cube (x + (3 : ℝ) ^ n • fun i ↦ (y.1 i : ℝ)) n)
      (fun y ↦ ?_) (fun y z h ↦ hdisj y.2 z.2 (Subtype.coe_ne_coe.2 h))
      fun y ↦ hg.mono_set (hsub y.1 y.2)
    exact (isOpen_openCubeSet _).measurableSet.const_vadd _
  have hvol (y : Vec d) : volume.real (cube y n) = volume.real (cube x n) := by
    simp only [cube, measureReal_def, measure_vadd]
  have htot : volume.real (cube x k) =
      Fintype.card (cellIndex d n k) * volume.real (cube x n) := by
    have hfin : volume (cube x k) ≠ ⊤ := by
      rw [cube, measure_vadd]
      exact (isBounded_openCubeSet _).measure_lt_top.ne
    simpa [hvol] using hsplit (integrableOn_const (C := (1 : ℝ)) hfin)
  simp only [volumeAverage, cellAvg, ← measureReal_def, hvol, finsum_eq_sum_of_fintype,
    Nat.card_eq_fintype_card, htot, hsplit hf, ← Finset.mul_sum, mul_inv, div_eq_inv_mul,
    mul_assoc]

end AnomalousScaling
