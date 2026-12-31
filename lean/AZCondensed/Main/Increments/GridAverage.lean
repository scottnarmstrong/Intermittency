module

public import AZCondensed.Prelim.Grid.Partition
public import AZCondensed.Frozen.Defs.latticeAverage
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.Geometry.CubeMeasure
import Homogenization.Geometry.TriadicPartition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spatial averaging on the increment grid

Adapted from `AnomalousScaling/Ext/Increment/ShiftAverage.lean` and
`AnomalousScaling/Model/CellPartition/Basic.lean`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal Pointwise

namespace AZCondensed.Increments

variable {d : ℕ}

theorem finite_increment_grid {n k : ℤ} (hk : n ≤ k) :
    (cellIndex d n k).Finite :=
  Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex hk]; positivity)

private theorem cube_cell_partition {n k : ℤ} (hk : n ≤ k) :
    (cellIndex d n k).PairwiseDisjoint (fun y ↦ cube (triadicLatticePoint n y) n) ∧
      (∀ y ∈ cellIndex d n k, cube (triadicLatticePoint n y) n ⊆ cube 0 k) ∧
      cube (0 : Vec d) k =ᵐ[volume]
        ⋃ y ∈ cellIndex d n k, cube (triadicLatticePoint n y) n := by
  have hcell (y : Fin d → ℤ) :
      cube (triadicLatticePoint n y) n = openCubeSet (⟨n, y⟩ : TriadicCube d) := by
    rw [openCubeSet_eq_translateSet_originCube_of_triadicCube, cube]
    ext x
    rw [mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      neg_add_eq_sub]
    have h : triadicCubeShift (⟨n, y⟩ : TriadicCube d) = triadicLatticePoint n y := by
      funext j
      exact mul_comm _ _
    rw [h]
  have h0 : cube (0 : Vec d) k = openCubeSet (originCube d k) := zero_vadd _ _
  have hmem {y : Fin d → ℤ} (hy : y ∈ cellIndex d n k) :
      (⟨n, y⟩ : TriadicCube d) ∈ descendantsAtScale (originCube d k) n :=
    (mem_descendantsAtScale_originCube_iff hk _).2 ⟨rfl, hy⟩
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
      · obtain ⟨rfl, hQ'⟩ := (mem_descendantsAtScale_originCube_iff hk Q).1 hQ
        exact Set.subset_biUnion_of_mem
          (u := fun y ↦ cubeSet (⟨Q.scale, y⟩ : TriadicCube d)) hQ'
    refine (cubeSet_ae_eq_openCubeSet (originCube d k)).symm.trans ?_
    rw [← hunion]
    exact (finite_increment_grid hk).eventuallyEqSet_iUnion
      fun y _ ↦ cubeSet_ae_eq_openCubeSet _

/-- The offset parametrization stays inside its grid cell and the containing cube. -/
theorem increment_shift_mem {n k : ℤ} (hk : n ≤ k) (y : cellIndex d n k)
    (υ : cube (0 : Vec d) 0) :
    triadicLatticePoint n y.1 + (3 : ℝ) ^ n • υ.1 ∈ cube (0 : Vec d) k := by
  apply (cube_cell_partition hk).2.1 _ y.2
  rw [Prelim.mem_cube_iff_coord]
  intro i
  have hu := Prelim.mem_cube_iff_coord.1 υ.2 i
  simp only [Pi.zero_apply, sub_zero, zpow_zero, mul_one] at hu
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
    abs_of_pos (show 0 < (3 : ℝ) ^ n by positivity)]
  simpa only [mul_comm ((3 : ℝ) ^ n)] using mul_lt_mul_of_pos_left hu (by positivity : 0 < (3 : ℝ) ^ n)

private theorem increment_volume_cube (y : Vec d) (n : ℤ) :
    volume (cube y n) = ENNReal.ofReal (((3 : ℝ) ^ n) ^ d) := by
  calc
    volume (cube y n) = ENNReal.ofReal ((volume (cube y n)).toReal) :=
      (ENNReal.ofReal_toReal (Model.cube_isDomain y n).2.1.measure_lt_top.ne).symm
    _ = _ := congrArg ENNReal.ofReal (Prelim.volume_cube_toReal y n)

private theorem map_increment_shift (y : Vec d) (n : ℤ) :
    Measure.map (fun υ : cube (0 : Vec d) 0 ↦ y + (3 : ℝ) ^ n • υ.1)
      (Measure.comap Subtype.val volume) =
      (volume (cube y n))⁻¹ • volume.restrict (cube y n) := by
  let a : ℝ := (3 : ℝ) ^ n
  have ha : 0 < a := by dsimp [a]; positivity
  let T (x : Vec d) := y + a • x
  have hTm : Measurable T := (measurable_const_smul a).const_add y
  have hpre : T ⁻¹' cube y n = cube (0 : Vec d) 0 := by
    ext x
    simp only [Set.mem_preimage, Prelim.mem_cube_iff_coord, T, Pi.add_apply, Pi.smul_apply,
      add_sub_cancel_left, Pi.zero_apply, sub_zero, zpow_zero, mul_one, smul_eq_mul,
      abs_mul, abs_of_pos ha]
    change (∀ i, a * |x i| < 1 / 2 * a) ↔ _
    rw [mul_comm (1 / 2 : ℝ) a]
    exact forall_congr' fun _ ↦ mul_lt_mul_iff_right₀ ha
  have hmap : Measure.map T volume = (volume (cube y n))⁻¹ • volume := by
    change Measure.map ((fun x : Vec d ↦ y + x) ∘ (a • ·)) volume = _
    rw [← Measure.map_map (measurable_const_add y) (measurable_const_smul a),
      Measure.map_addHaar_smul volume ha.ne', Measure.map_smul _ (measurable_const_add y).aemeasurable,
      (measurePreserving_add_left volume y).map_eq, increment_volume_cube,
      Module.finrank_fin_fun, abs_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity : 0 < a ^ d)]
  let j : cube (0 : Vec d) 0 → Vec d := Subtype.val
  have hj : Measurable j := measurable_subtype_coe
  have hmapj : (Measure.comap j volume).map j = volume.restrict (cube (0 : Vec d) 0) :=
    map_comap_subtype_coe (Model.cube_isDomain (0 : Vec d) 0).1.measurableSet volume
  change Measure.map (T ∘ j) (Measure.comap j volume) = _
  have hm : (volume.map T).restrict (cube y n) =
      (volume.restrict (T ⁻¹' cube y n)).map T :=
    Measure.restrict_map hTm (Model.cube_isDomain y n).1.measurableSet
  rw [← Measure.map_map hTm hj, hmapj, ← hpre, ← hm, hmap, Measure.restrict_smul]

private theorem increment_laverage_cell (y : Vec d) (n : ℤ) {f : Vec d → ℝ≥0∞}
    (hf : Measurable f) :
    (⨍⁻ x in cube y n, f x ∂volume) =
      ∫⁻ υ : cube (0 : Vec d) 0, f (y + (3 : ℝ) ^ n • υ.1)
        ∂Measure.comap Subtype.val volume := by
  have hT : Measurable (fun υ : cube (0 : Vec d) 0 ↦ y + (3 : ℝ) ^ n • υ.1) :=
    (measurable_const_add y).comp ((measurable_const_smul ((3 : ℝ) ^ n)).comp measurable_subtype_coe)
  rw [← lintegral_map hf hT, map_increment_shift, setLAverage_eq']

/-- The spatial average is the arithmetic mean of the unit-offset integrals. -/
theorem increment_laverage_partition {n k : ℤ} (hk : n ≤ k) {f : Vec d → ℝ≥0∞}
    (hf : Measurable f) [Fintype (cellIndex d n k)] :
    (⨍⁻ x in cube (0 : Vec d) k, f x ∂volume) =
      (Fintype.card (cellIndex d n k) : ℝ≥0∞)⁻¹ *
        ∑ y : cellIndex d n k, ∫⁻ υ : cube (0 : Vec d) 0,
          f (triadicLatticePoint n y.1 + (3 : ℝ) ^ n • υ.1)
          ∂Measure.comap Subtype.val volume := by
  obtain ⟨hdisj, -, hae⟩ := cube_cell_partition (d := d) hk
  let C (y : cellIndex d n k) := cube (triadicLatticePoint n y.1) n
  have hcover : cube (0 : Vec d) k =ᵐ[volume] ⋃ y, C y := by
    simpa only [Set.biUnion_eq_iUnion, C] using hae
  have hpair : Pairwise (fun i j ↦ Disjoint (C i) (C j)) :=
    fun i j hij ↦ hdisj i.2 j.2 (Subtype.val_injective.ne hij)
  have hmeas (y : cellIndex d n k) : MeasurableSet (C y) := (Model.cube_isDomain _ _).1.measurableSet
  have hvol (y : cellIndex d n k) : volume (C y) = volume (cube (0 : Vec d) n) := by
    change volume (cube (triadicLatticePoint n y.1) n) = _
    rw [increment_volume_cube, increment_volume_cube]
  have htot : volume (cube (0 : Vec d) k) =
      (Fintype.card (cellIndex d n k) : ℝ≥0∞) * volume (cube (0 : Vec d) n) := by
    rw [measure_congr hcover, measure_iUnion hpair hmeas, tsum_fintype]
    simp only [hvol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [setLAverage_eq', lintegral_smul_measure, setLIntegral_congr hcover,
    lintegral_iUnion hmeas hpair, tsum_fintype, smul_eq_mul]
  rw [htot, ENNReal.mul_inv, mul_assoc, Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro y _
    have h := increment_laverage_cell (triadicLatticePoint n y.1) n hf
    rw [setLAverage_eq', lintegral_smul_measure, smul_eq_mul] at h
    change (volume (cube (0 : Vec d) n))⁻¹ * (∫⁻ x in C y, f x) = _
    rw [← hvol y]
    exact h
  · exact Or.inr (Model.cube_isDomain (0 : Vec d) n).2.1.measure_lt_top.ne
  · exact Or.inr (by rw [increment_volume_cube]; positivity)

end AZCondensed.Increments
