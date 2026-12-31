module

public import AZCondensed.Frozen.Defs.latticeAverage
public import AZCondensed.Frozen.Defs.cube
public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.Defs.threeScaleRemainderGrad
public import Algsuperdiff.Section4.Support.Events
public import Homogenization.CoarseGraining.Definitions
import AZCondensed.Slopes.BandRowA.SlopeIdentity
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Prelim.Grid.Cover
import AZCondensed.Model.Meas.Observation
import AZCondensed.Local.ShellB.ComparisonData
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.Geometry.TriadicCubeTranslation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Spatial gradient averages on the lattice of observation cubes. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem gridMean_integral_translate (z x : Vec d) (k : ℤ) :
    MeasurePreserving (fun y : Vec d ↦ z + y)
      (volume.restrict (cube x k)) (volume.restrict (cube (z + x) k)) := by
  let T (y : Vec d) := z + y
  have he : T ⁻¹' cube (z + x) k = cube x k := by
    ext y
    change z + y ∈ cube (z + x) k ↔ y ∈ cube x k
    simp only [Prelim.mem_cube_iff_coord, Pi.add_apply, add_sub_add_left_eq_sub]
  have h := (measurePreserving_add_left volume z).restrict_preimage_emb
    (Homeomorph.addLeft z).measurableEmbedding (cube (z + x) k)
  change MeasurePreserving T (volume.restrict (T ⁻¹' cube (z + x) k)) _ at h
  rw [he] at h
  exact h

private theorem gridMean_average_translate (z x : Vec d) (k : ℤ) (f : Vec d → ℝ) :
    volumeAverage (cube x k) (fun y ↦ f (z + y)) = volumeAverage (cube (z + x) k) f := by
  have h := (gridMean_integral_translate z x k).integral_comp
    (Homeomorph.addLeft z).measurableEmbedding f
  unfold volumeAverage
  rw [Prelim.volume_cube_toReal, Prelim.volume_cube_toReal, ← h]

private theorem gridMean_lattice_cube (k : ℤ) (a : Fin d → ℤ) :
    openCubeSet (⟨k, a⟩ : TriadicCube d) = cube (triadicLatticePoint k a) k := by
  rw [openCubeSet_eq_translateSet_originCube_of_triadicCube, cube]
  ext x
  rw [mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_eq_sub]
  have h : triadicCubeShift (⟨k, a⟩ : TriadicCube d) = triadicLatticePoint k a := by
    funext j
    exact mul_comm _ _
  rw [h]

private theorem gridMean_origin_partition {k m : ℤ} (hkm : k ≤ m)
    (f : Vec d → ℝ) (hf : IntegrableOn f (cube (0 : Vec d) m)) :
    volumeAverage (cube (0 : Vec d) m) f =
      latticeAverage 0 k m (fun y ↦ volumeAverage (cube y k) f) := by
  classical
  have h0 : cube (0 : Vec d) m = openCubeSet (originCube d m) := zero_vadd _ _
  rw [h0] at hf ⊢
  let q := (m - k).toNat
  have h := volumeAverage_openCubeSet_eq_descendantAverages (originCube d m) q f hf
  let E : (Fin d → ℤ) ↪ TriadicCube d := ⟨fun a ↦ ⟨k, a⟩,
    fun _ _ he ↦ congrArg TriadicCube.index he⟩
  have hfini : (cellIndex d k m).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex hkm]; positivity)
  have heq : descendantsAtDepth (originCube d m) q = hfini.toFinset.map E := by
    have hkm' : k ≤ (originCube d m).scale := hkm
    change descendantsAtDepth (originCube d m) ((originCube d m).scale - k).toNat = _
    rw [← descendantsAtScale_eq_descendantsAtDepth _ hkm']
    ext Q
    rw [mem_descendantsAtScale_originCube_iff hkm, Finset.mem_map]
    constructor
    · rintro ⟨hs, hi⟩
      refine ⟨Q.index, hfini.mem_toFinset.2 hi, ?_⟩
      cases Q
      cases hs
      rfl
    · rintro ⟨a, ha, rfl⟩
      exact ⟨rfl, hfini.mem_toFinset.1 ha⟩
  rw [h, descendantsAverage, heq, Finset.card_map, Finset.sum_map]
  simp only [latticeAverage, zero_add, finsum_mem_eq_finite_toFinset_sum _ hfini,
    Set.ncard_eq_toFinset_card _ hfini, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun U ↦ volumeAverage U f) (gridMean_lattice_cube k a)

/-- The spatial mean on a cube is the arithmetic mean of the means over its
translated lattice subcubes. Cube boundaries have zero volume. -/
private theorem volumeAverage_eq_latticeAverage_subcubes {k m : ℤ} (hkm : k ≤ m)
    (z : Vec d) (f : Vec d → ℝ) (hf : IntegrableOn f (cube z m)) :
    volumeAverage (cube z m) f =
      latticeAverage z k m (fun y ↦ volumeAverage (cube y k) f) := by
  have h := gridMean_integral_translate z (0 : Vec d) m
  rw [add_zero] at h
  have hI : IntegrableOn (fun x ↦ f (z + x)) (cube (0 : Vec d) m) :=
    (h.map_eq.symm ▸ hf : Integrable f ((volume.restrict (cube (0 : Vec d) m)).map
      (fun x : Vec d ↦ z + x))).comp_measurable h.measurable
  rw [← show volumeAverage (cube (0 : Vec d) m) (fun x ↦ f (z + x)) =
      volumeAverage (cube z m) f from (gridMean_average_translate z 0 m f).trans
        (by rw [add_zero]), gridMean_origin_partition hkm _ hI]
  simp only [latticeAverage, zero_add, gridMean_average_translate]

private theorem gridMean_latticeAverage_congr {k m : ℤ} (hkm : k ≤ m)
    (z : Vec d) {f g : Vec d → ℝ}
    (h : ∀ a ∈ cellIndex d k m, f (z + triadicLatticePoint k a) = g (z + triadicLatticePoint k a)) :
    latticeAverage z k m f = latticeAverage z k m g := by
  classical
  have hfini : (cellIndex d k m).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex hkm]; positivity)
  unfold latticeAverage
  simp only [finsum_mem_eq_finite_toFinset_sum _ hfini]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  exact h a (hfini.mem_toFinset.1 ha)

theorem band_row_latticeAverage_sub {k m : ℤ} (hkm : k ≤ m)
    (z : Vec d) (f g : Vec d → ℝ) :
    latticeAverage z k m (fun y ↦ f y - g y) = latticeAverage z k m f - latticeAverage z k m g := by
  classical
  have hfini : (cellIndex d k m).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex hkm]; positivity)
  simp only [latticeAverage, finsum_mem_eq_finite_toFinset_sum _ hfini, Finset.sum_sub_distrib,
    sub_div]

private theorem gridMean_subcube_subset (z : Vec d) {k m : ℤ} (hkm : k ≤ m)
    {a : Fin d → ℤ} (ha : a ∈ cellIndex d k m) :
    cube (z + triadicLatticePoint k a) k ⊆ cube z m := by
  refine (Prelim.cube_subset_cube_iff hkm _ _).2 ?_
  rw [add_sub_cancel_left]
  exact Prelim.latticePoint_margin hkm ha

private theorem gridMean_integrable_component (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (e : Vec d) (i : Fin d) :
    IntegrableOn (fun x ↦ harmonicCubeGrad M z m ω e x i) (cube z m) := by
  let : IsFiniteMeasure (volume.restrict (cube z m)) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain z m).2.1.measure_lt_top.ne
  exact ((Local.memVectorL2_harmonicCubeGrad M z m ω e).eval i).integrable one_le_two

/-- The spatial identity in the proof of Proposition 8.4, before taking expectations. The cell
difference is averaged on the two nested grids. -/
theorem comparison_gradient_grid_identity (M : ABKModel d) (m L c : ℤ)
    (hcL : c ≤ L) (hLm : L ≤ m) (ω : ℤ → ShellField d) (e : Vec d) (i : Fin d) :
    let u := harmonicCubeGrad M 0 m ω e
    let v := fun z ↦ harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) e)
    volumeAverage (cube 0 (m - 2)) (fun x ↦ u x i) -
      latticeAverage 0 (L - 2) (m - 2) (fun z ↦ volumeAverage (cube z (L - 2)) (fun x ↦ v z x i)) =
    latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2) (fun z' ↦
      vecDot (observationVector M (c - 2) (Pi.single i 1) none z' c z' ω)
        (matVecMul (twoLevelSigma M m L c z z' ω) e) +
      volumeAverage (cube z' (c - 2)) (fun x ↦ threeScaleRemainderGrad M m L c z z' ω e x i))) := by
  intro u v
  have hL : L - 2 ≤ m - 2 := by omega
  have hc : c - 2 ≤ L - 2 := by omega
  have hu : IntegrableOn (fun x ↦ u x i) (cube 0 m) := gridMean_integrable_component M 0 m ω e i
  have hsub (x : Vec d) (j : ℤ) : cube x (j - 2) ⊆ cube x j :=
    (Prelim.cube_subset_cube_iff (by omega) _ _).2 (by
      simp only [sub_self, norm_zero, mul_zero, sub_nonneg]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega))
  rw [volumeAverage_eq_latticeAverage_subcubes hL _ _ (hu.mono_set (hsub 0 m)),
    ← band_row_latticeAverage_sub hL]
  apply gridMean_latticeAverage_congr hL
  intro a ha
  simp only [zero_add]
  let z := triadicLatticePoint (L - 2) a
  have hzu : cube z (L - 2) ⊆ cube 0 m :=
    (by simpa only [zero_add] using gridMean_subcube_subset (0 : Vec d) hL ha :
      cube z (L - 2) ⊆ cube 0 (m - 2)).trans (hsub 0 m)
  have hv : IntegrableOn (fun x ↦ v z x i) (cube z L) := gridMean_integrable_component M z L ω _ i
  have hes : volumeAverage (cube z (L - 2)) (fun x ↦ u x i) -
        volumeAverage (cube z (L - 2)) (fun x ↦ v z x i) =
      volumeAverage (cube z (L - 2)) (fun x ↦ u x i - v z x i) := by
    unfold volumeAverage
    rw [integral_sub (hu.mono_set hzu) (hv.mono_set (hsub z L)), mul_sub]
  rw [hes]
  have hi : IntegrableOn (fun x ↦ u x i - v z x i) (cube z (L - 2)) :=
    (hu.mono_set hzu).sub (hv.mono_set (hsub z L))
  rw [volumeAverage_eq_latticeAverage_subcubes hc z _ hi]
  apply gridMean_latticeAverage_congr hc
  intro b hb
  let z' := z + triadicLatticePoint (c - 2) b
  have hz' : z' ∈ Set.range (triadicLatticePoint (c - 2)) := by
    rw [← Prelim.range_latticePoint_add_eq hc a]
    exact ⟨b, rfl⟩
  have hcell := gridMean_subcube_subset z hc hb
  have hh := comparison_gradient_cell_identity_of_inputs
    (fun M n m z y e' ξ hnm hz hy hyz obs he ω ↦
      Model.observationVector_dot M n m hnm z y e' hz hy hyz obs
        (fun ho ↦ by
          rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, he ho, one_pow]) ω ξ)
    M m L c z z' (by
      obtain ⟨b, hb⟩ := hz'
      exact ⟨b, hb.symm⟩)
    (Set.subset_inter (hcell.trans (hsub z L)) (hcell.trans hzu))
    ω e (Pi.single i 1)
  change Pi.single i (1 : ℝ) ⬝ᵥ volumeAverageVec (cube z' (c - 2)) (u - v z) = _ +
    Pi.single i (1 : ℝ) ⬝ᵥ volumeAverageVec (cube z' (c - 2))
      (threeScaleRemainderGrad M m L c z z' ω e) at hh
  simpa only [single_dotProduct, one_mul, volumeAverageVec, Pi.sub_apply] using hh

end AZCondensed.Slopes
