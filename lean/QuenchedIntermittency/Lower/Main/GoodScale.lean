module

public import QuenchedIntermittency.Lower.Bad.Path
public import QuenchedIntermittency.Lower.Cells.Index
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import QuenchedIntermittency.Lower.Bad.NestedGeometry
import QuenchedIntermittency.Lower.Main.Slopes
import QuenchedIntermittency.Lower.Main.Interior
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Split.Start.Geom
import IntermittentField.Inviscid.Coarse.Geometry

/-! # Energy at a good scale

The cells retained in Step 4 of Theorem 3.1 carry four fifths of the
energy. Regroup them by their good ancestors at a scale with sufficient
energy, as in `05-lower.tex:36`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open scoped Function

namespace QuenchedIntermittency

variable {d : ℕ}

/-- A cell of scale `a` whose centre lies in an aligned cell of scale `b ≥ a` lies in it. -/
theorem qilowC_aligned_subcell {a b : ℤ} (hab : a ≤ b) {i j : Fin d → ℤ}
    (hi : latticePt a i ∈ cube (latticePt b j) b) :
    cube (latticePt a i) a ⊆ cube (latticePt b j) b := by
  change i ∈ lowCellsOf a b j at hi
  rw [lowCellsOf_eq_image hab j] at hi
  obtain ⟨z, hz, rfl⟩ := hi
  rw [latticePt_add_lowShift hab]
  exact (cube_cellPartition hab (latticePt b j)).2.1 z hz

private theorem qilowC_same_interior {U : Set (Vec d)} {a s : ℤ} (ha : a ≤ s)
    {i : Fin d → ℤ} {x : Vec d} (hx : x ∈ cube (latticePt a i) a) :
    x ∈ lowInteriorRegion U s ↔ latticePt a i ∈ lowInteriorRegion U s := by
  have hcell := cellOf_eq_of_mem hx
  have h (z : Fin d → ℤ) :
      x ∈ cube (latticePt s z) s ↔ latticePt a i ∈ cube (latticePt s z) s := by
    refine ⟨fun hz ↦ ?_, fun hz ↦ qilowC_aligned_subcell ha hz hx⟩
    have H := qilowB_lattice_mem_ancestor ha i
    rw [← hcell, gnsplit_cellOf_cellOf ha, cellOf_eq_of_mem hz] at H
    simpa only [hcell] using H
  simp only [lowInteriorRegion, Set.mem_iUnion, exists_prop, h]

/-- At one of the tested scales, good interior cells carry at least
two twenty-fifths of the energy of the parent cube. -/
theorem qilowC_select_energy_scale [NeZero d] {Ω : Type*} (ω : Ω) {L s m' : ℤ}
    (y : Fin d → ℤ) {Δ T : ℕ} (hT : 0 < T) (hLs : L ≤ s)
    (hsm : s ≤ m') (hlt : ∀ t : Fin T, lowScale L 0 Δ (t.val + 1) ≤ s)
    (good : ℤ → (Fin d → ℤ) → Set Ω) (f : Vec d → ℝ) (hf₀ : ∀ x, 0 ≤ f x) :
    let U := cube (latticePt m' y) m'
    let I := lowInteriorRegion U s
    let V := lowBadRegion L I (lowBadCellEvent L Δ T good) ω
    IntegrableOn f U →
    (∫ x in U \ I, f x) + (∫ x in V, f x) ≤ 1 / 5 * (∫ x in U, f x) →
    ∃ t : Fin T,
      let l := lowScale L 0 Δ (t.val + 1)
      ∃ G : Finset (Fin d → ℤ),
        (∀ j ∈ G, latticePt l j ∈ I ∧ ω ∈ good l j) ∧
        2 / 25 * (∫ x in U, f x) ≤ ∑ j ∈ G, ∫ x in cube (latticePt l j) l, f x := by
  classical
  intro U I V hf hdiscard
  let C (r : ℤ) (i : Fin d → ℤ) := cube (latticePt r i) r
  let D := (lowCellsOf_finite (hLs.trans hsm) y).toFinset
  let e (i : Fin d → ℤ) := ∫ x in C L i, f x
  let S := D.filter (fun i ↦ latticePt L i ∉ I)
  let B := D.filter (fun i ↦ latticePt L i ∈ I ∧ ω ∈ lowBadCellEvent L Δ T good i)
  let P := D.filter (fun i ↦ latticePt L i ∈ I ∧ ω ∉ lowBadCellEvent L Δ T good i)
  have he (i) : 0 ≤ e i := integral_nonneg (fun x ↦ hf₀ x)
  have hD (i) (hi : i ∈ D) : C L i ⊆ U :=
    qilowC_aligned_subcell (hLs.trans hsm) ((lowCellsOf_finite (hLs.trans hsm) y).mem_toFinset.1 hi)
  have hsum (A : Finset (Fin d → ℤ)) {W : Set (Vec d)} (hW : W ⊆ U)
      (hA : ∀ i ∈ A, C L i ⊆ W) : (∑ i ∈ A, e i) ≤ ∫ x in W, f x := by
    change (∑ i ∈ A, ∫ x in C L i, f x) ≤ _
    rw [← integral_biUnion_finset (s := C L) A (fun i _ ↦ measurableSet_cube _ _)
      (fun i _ j _ hij ↦ ivcoarse_cube_disjoint L hij) (fun i hi ↦ hf.mono_set ((hA i hi).trans hW))]
    exact setIntegral_mono_set (hf.mono_set hW) (Filter.Eventually.of_forall hf₀)
      (Filter.Eventually.of_forall (Set.iUnion₂_subset hA))
  have hcover : U =ᵐ[volume] ⋃ i ∈ D, C L i := by
    have h := (cube_cellPartition (hLs.trans hsm) (latticePt m' y)).2.2
    convert h using 1
    ext x
    simp only [D, Set.mem_iUnion, Set.Finite.mem_toFinset, lowCellsOf_eq_image (hLs.trans hsm) y,
      Set.mem_image, exists_prop, C]
    have hshift (j : Fin d → ℤ) :
        cube (latticePt L (j + IntermittentField.dcScale L m' y)) L =
          cube (latticePt m' y + (3 : ℝ) ^ L • (fun i ↦ (j i : ℝ))) L := by
      rw [latticePt_add_lowShift (hLs.trans hsm)]
      rfl
    refine ⟨fun ⟨i, ⟨j, hj, hj'⟩, hx⟩ ↦ ⟨j, hj, ?_⟩, fun ⟨j, hj, hx⟩ ↦ ?_⟩
    · rwa [← hshift, hj']
    · exact ⟨j + IntermittentField.dcScale L m' y, ⟨j, hj, rfl⟩, (hshift j).symm ▸ hx⟩
  have htotal : (∫ x in U, f x) = ∑ i ∈ D, e i := by
    rw [setIntegral_congr_set hcover]
    exact integral_biUnion_finset D (fun i _ ↦ measurableSet_cube _ _)
      (fun i _ j _ hij ↦ ivcoarse_cube_disjoint L hij) (fun i hi ↦ hf.mono_set (hD i hi))
  have hS := hsum S (W := U \ I) Set.sdiff_subset (fun i hi x hx ↦
    ⟨hD i (Finset.mem_filter.1 hi).1 hx,
      fun h ↦ (Finset.mem_filter.1 hi).2 ((qilowC_same_interior hLs hx).1 h)⟩)
  have hV : V ⊆ U := by
    refine Set.iUnion_subset fun i ↦ Set.iUnion₂_subset fun (hi : latticePt L i ∈ I) _ ↦ ?_
    exact (qilowC_interior_base_cells hLs hsm y).2 i hi
  have hB := hsum B hV (fun i hi ↦
    (qilowB_cell_subset_bad_region_iff L (Finset.mem_filter.1 hi).2.1 _ _).2
      (Finset.mem_filter.1 hi).2.2)
  have hsplit : (∑ i ∈ S, e i) + (∑ i ∈ B, e i) + (∑ i ∈ P, e i) = ∑ i ∈ D, e i := by
    simp only [S, B, P, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hI : latticePt L i ∈ I <;> by_cases hbad : ω ∈ lowBadCellEvent L Δ T good i <;>
      simp [hI, hbad]
  have hP : 4 / 5 * (∫ x in U, f x) ≤ ∑ i ∈ P, e i := by
    linarith only [hsplit, htotal, hS, hB, hdiscard]
  let r (t : Fin T) := lowScale L 0 Δ (t.val + 1)
  let par (t : Fin T) (i : Fin d → ℤ) := cellOf (r t) (latticePt L i)
  have hL (t : Fin T) : L ≤ r t := by
    change L ≤ L - 0 + ((t.val + 1 : ℕ) : ℤ) * (Δ : ℤ)
    rw [sub_zero]
    exact le_add_of_nonneg_right (by positivity)
  have hap (t : Fin T) (i : Fin d → ℤ) : latticePt L i ∈ C (r t) (par t i) :=
    qilowB_lattice_mem_ancestor (hL t) i
  let R (t : Fin T) := P.filter (fun i ↦ ω ∈ good (r t) (par t i))
  obtain ⟨t, ht⟩ := qilowC_exists_good_scale T hT P R e (∫ x in U, f x) he hP (by
    intro i hi
    have hbad := (Finset.mem_filter.1 hi).2.2
    simpa only [R, r, par, Finset.mem_filter, hi, true_and, lowBadCellEvent, Set.mem_ofPred_eq, not_lt]
      using hbad)
  let G := (R t).image (par t)
  have hG (j) (hj : j ∈ G) : latticePt (r t) j ∈ I ∧ ω ∈ good (r t) j := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨(qilowC_same_interior (hlt t) (hap t i)).1 (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).2.1,
      (Finset.mem_filter.1 hi).2⟩
  refine ⟨t, G, hG, ht.trans ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := par t) (t := G)
    (fun i hi ↦ Finset.mem_image_of_mem _ hi) e]
  refine Finset.sum_le_sum fun j hj ↦ hsum _ ((qilowC_interior_base_cells (hlt t) hsm y).2 j (hG j hj).1) ?_
  intro i hi
  rw [← (Finset.mem_filter.1 hi).2]
  exact qilowC_aligned_subcell (hL t) (hap t i)

end QuenchedIntermittency
