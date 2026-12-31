module

public import SpontaneousStochasticity.LocalBlock.AssignmentIndex
public import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Measure.Basic

/-! # The assigned cells and the exterior fraction -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open scoped ENNReal

/-- An assigned child must meet the top cube with its open support cube. -/
@[expose] noncomputable def localBlock_assignedChildren {d : ℕ} (M : ℕ)
    (b L : ℝ) (a : Fin d → ℤ) : Finset (Fin d → ℤ) := by
  classical
  exact (localBlock_childIndices M a).filter fun l =>
    (openCube (fun i => b * (l i : ℝ)) (3 * b) ∩ openCube 0 L).Nonempty

/-- The nonempty assigned groups within the outer layer of candidate parents. -/
@[expose] noncomputable def localBlock_assignedGroups (d M N : ℕ)
    (b L : ℝ) : Finset (Fin d → ℤ) := by
  classical
  exact (localBlock_parentGrid d (N + 1)).filter fun a =>
    (localBlock_assignedChildren M b L a).Nonempty

private theorem localBlock_parentCubes_disjoint {d : ℕ} {B : ℝ} (hB : 0 < B)
    {a b : Fin d → ℤ} (hab : a ≠ b) :
    Disjoint (openCube (fun i => B * (a i : ℝ)) B)
      (openCube (fun i => B * (b i : ℝ)) B) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, a i ≠ b i := not_forall.mp (mt funext hab)
  rw [Set.disjoint_left]
  intro x hx hy
  have ha := Set.mem_pi.1 hx i (Set.mem_univ _)
  have hb := Set.mem_pi.1 hy i (Set.mem_univ _)
  change B * (a i : ℝ) - B / 2 < x i ∧ x i < B * (a i : ℝ) + B / 2 at ha
  change B * (b i : ℝ) - B / 2 < x i ∧ x i < B * (b i : ℝ) + B / 2 at hb
  rcases lt_or_gt_of_ne hi with hab' | hab'
  · have hc : (a i : ℝ) + 1 ≤ (b i : ℝ) := by
      exact_mod_cast (show a i + 1 ≤ b i by omega)
    have hm := mul_le_mul_of_nonneg_left hc hB.le
    rw [mul_add, mul_one] at hm
    linarith only [hm, ha.2, hb.1]
  · have hc : (b i : ℝ) + 1 ≤ (a i : ℝ) := by
      exact_mod_cast (show b i + 1 ≤ a i by omega)
    have hm := mul_le_mul_of_nonneg_left hc hB.le
    rw [mul_add, mul_one] at hm
    linarith only [hm, ha.1, hb.2]

/-- The centered grid covers the top cube up to a set of zero volume.
Only faces of the open parent cubes can be missed. -/
theorem localBlock_interiorParents_cover (d N : ℕ) {B : ℝ} (hB : 0 < B) :
    let Q := openCube (0 : Vec d) ((2 * (N : ℝ) + 1) * B)
    let U := ⋃ a ∈ localBlock_parentGrid d N, openCube (fun i => B * (a i : ℝ)) B
    volume (Q \ U) = 0 := by
  intro Q U
  have hsub : U ⊆ Q := by
    intro x hx
    simp only [U, Set.mem_iUnion] at hx
    obtain ⟨a, ha, hx⟩ := hx
    exact (localBlock_parentCube_subset_iff hB a).2 ha hx
  have hmeas : ∀ a : Fin d → ℤ, MeasurableSet (openCube (fun i => B * (a i : ℝ)) B) := by
    intro a
    rw [Classical.openCube_eq_supBall _ hB]
    exact measurableSet_ball
  have hUm : MeasurableSet U := by
    exact (localBlock_parentGrid d N).measurableSet_biUnion (fun a _ => hmeas a)
  have hvol : volume U = volume Q := by
    change volume (⋃ a ∈ localBlock_parentGrid d N,
      openCube (fun i => B * (a i : ℝ)) B) = _
    rw [measure_biUnion_finset (fun _ _ _ _ hab => localBlock_parentCubes_disjoint hB hab)
      (fun a _ => hmeas a)]
    simp_rw [Classical.volume_openCube_side _ hB]
    rw [Finset.sum_const, nsmul_eq_mul, localBlock_card_parentGrid, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    change _ = volume (openCube 0 ((2 * (N : ℝ) + 1) * B))
    rw [Classical.volume_openCube_side _ (by positivity), mul_pow]
    push_cast
    rfl
  have hv : volume U ≠ ⊤ := by
    rw [hvol]
    change volume (openCube 0 ((2 * (N : ℝ) + 1) * B)) ≠ ⊤
    rw [Classical.volume_openCube_side _ (by positivity)]
    exact ENNReal.ofReal_ne_top
  rw [measure_sdiff hsub hUm.nullMeasurableSet hv, hvol, tsub_self]

/-- The top-cube overlap filter keeps every child of an interior parent,
and keeps at most the unfiltered number of children of an exterior parent. -/
theorem localBlock_assignedChildren_eq_of_subset {d M : ℕ} {b L : ℝ}
    (hb : 0 < b) (a : Fin d → ℤ)
    (hsub : openCube (fun i => (b * (2 * (M : ℝ) + 1)) * (a i : ℝ))
      (b * (2 * (M : ℝ) + 1)) ⊆ openCube 0 L) :
    localBlock_assignedChildren M b L a = localBlock_childIndices M a := by
  classical
  unfold localBlock_assignedChildren
  exact Finset.filter_eq_self.mpr fun _ hl => localBlock_interior_child_meets hb hsub hl

/-- A child meeting the top cube is assigned to one of the recorded groups.
Here the two odd ratios are the parent-to-spacing and top-to-parent ratios
of `sections/05-contraction.tex:470`. -/
theorem localBlock_parentIndex_mem_assignedGroups {d M N : ℕ} {b B L : ℝ}
    (hb : 0 < b) (hB : 0 < B) (hchild : 3 * b < B)
    (hM : B = b * (2 * (M : ℝ) + 1)) (hN : L = (2 * (N : ℝ) + 1) * B)
    (l : Fin d → ℤ) (hl : (openCube (fun i => b * (l i : ℝ)) (3 * b) ∩ openCube 0 L).Nonempty) :
    localBlock_parentIndex M l ∈ localBlock_assignedGroups d M N b L := by
  classical
  let a := localBlock_parentIndex M l
  have ha : l ∈ localBlock_childIndices M a := localBlock_mem_parentIndex M l
  have hadd (i : Fin d) : B * (a i : ℝ) - B / 2 ≤ b * (l i : ℝ) ∧
      b * (l i : ℝ) < B * (a i : ℝ) + B / 2 := by
    have hh := localBlock_mem_childIndices.mp ha i
    rw [hM]
    exact ⟨by
      convert mul_le_mul_of_nonneg_left hh.1 hb.le using 1
      ring, by
      convert mul_lt_mul_of_pos_left hh.2 hb using 1
      ring⟩
  have houter : a ∈ localBlock_parentGrid d (N + 1) :=
    localBlock_assignedParent_mem_outerGrid hB hchild hadd (hN ▸ hl)
  exact Finset.mem_filter.mpr ⟨houter, ⟨l, Finset.mem_filter.mpr ⟨ha, hl⟩⟩⟩

/-- Applying the extra-layer estimate to the actual nonempty assignment
groups gives the exterior-to-interior count ratio from the boundary
estimate at `sections/05-contraction.tex:488`. -/
theorem localBlock_assignedGroups_exteriorFraction_le {d M N : ℕ} {b L : ℝ} {m h n1 : ℤ}
    (hN : 2 * (N : ℝ) + 1 = (3 : ℝ) ^ (m + h - n1)) :
    ((localBlock_assignedGroups d M N b L \ localBlock_parentGrid d N).card : ℝ) /
        (localBlock_parentGrid d N).card ≤
      (2 * d * (3 : ℝ) ^ (d - 1)) * (3 : ℝ) ^ (n1 - m - h) := by
  classical
  apply localBlock_boundary_count _ hN
  exact Finset.filter_subset _ _

end SpontaneousStochasticity.LocalBlock
