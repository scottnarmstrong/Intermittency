module

public import MatrixChaos.Spectra.Addresses.Subdivision
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MatrixChaos.Frozen.openCube_isOpen
import MatrixChaos.Spectra.Addresses.TriadicMeasure
import Mathlib.Analysis.Convex.Measure

/-! Null faces of the triadic grid: additivity of masses under subdivision and the comparison of
the neighbour sum with the mass of the open triple (`12-spectra.tex:157, 163`). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos.Spectra

open Addresses

variable {d : ℕ}

theorem exists_mem_triadicCell (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube a r hr) (n : ℕ) :
    ∃ k : TriadicIndex d n, x ∈ triadicCell a hr n k := by
  induction n with
  | zero => exact ⟨default, by rwa [triadicCell_zero]⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    rw [triadicCell_eq_iUnion_children] at hk
    obtain ⟨j, hj⟩ := mem_iUnion.1 hk
    exact ⟨_, hj⟩

theorem triadicCell_subset_root (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (k : TriadicIndex d n) : triadicCell a hr n k ⊆ closedCube a r hr := by
  induction n with
  | zero => rw [triadicCell_zero]
  | succ n ih =>
    obtain ⟨⟨l, j⟩, rfl⟩ := (triadicChildren d n).surjective k
    exact (triadicCell_subset_parent a hr n l j).trans (ih l)

theorem triadicCell_isBounded (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (k : TriadicIndex d n) : Bornology.IsBounded (triadicCell a hr n k) :=
  Metric.isBounded_iff.2 ⟨_, fun _ hx _ hy => dist_le_triadicCell_side_diagonal hx hy⟩

theorem volume_triadicCell_inter (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) {n : ℕ}
    {k l : TriadicIndex d n} (hkl : k ≠ l) :
    volume (triadicCell a hr n k ∩ triadicCell a hr n l) = 0 := by
  obtain ⟨i, j, h⟩ := triadicCell_inter_subset_coordinate_face a hr hkl
  exact measure_mono_null h (volume_address_coordinate_face i _)

/-- Integrals over a cell are the sums of the integrals over its children. -/
theorem setIntegral_triadicCell_eq_sum_children {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (k : TriadicIndex d n) {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IntegrableOn f (triadicCell a hr n k)) :
    (∫ x in triadicCell a hr n k, f x) =
      ∑ j, ∫ x in triadicCell a hr (n + 1) (triadicChildren d n (k, j)), f x := by
  rw [triadicCell_eq_iUnion_children] at hf ⊢
  rw [integral_iUnion_ae (fun j => (triadicCell_isClosed a hr _ _).measurableSet.nullMeasurableSet)
    ?_ hf, tsum_fintype]
  intro i j hij
  exact volume_triadicCell_inter a hr fun h =>
    hij (congrArg Prod.snd ((triadicChildren d n).injective h))

theorem volume_closure_tripleCube_diff (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume (closure (tripleCube a r hr) \ tripleCube a r hr) = 0 := by
  have hc : Convex ℝ (tripleCube a r hr) :=
    (convex_ball _ _).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
  have h := hc.addHaar_frontier volume
  rwa [(show IsOpen (tripleCube a r hr) from openCube_isOpen _ _ _).frontier_eq] at h

/-- For a measure that does not charge the faces, the neighbour sum of the address measure is at
most the mass of the open triple. -/
theorem sum_triadicNeighbors_le_tripleCube {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (n : ℕ) (k : TriadicIndex d n)
    (hface : ∀ i j : TriadicIndex d n, i ≠ j →
      ν (triadicCell a hr n i ∩ triadicCell a hr n j) = 0) :
    let T := tripleCube (a + WithLp.toLp 2 (fun i => (r / 3 ^ n) * (k i : ℝ))) (r / 3 ^ n)
      (by positivity)
    ν (closure T \ T) = 0 → (∑ l ∈ triadicNeighbors n k, ν (triadicCell a hr n l)) ≤ ν T := by
  intro T hT
  rw [← measure_biUnion_finset₀ (fun i _ j _ hij => hface i j hij)
    fun l _ => (triadicCell_isClosed a hr n l).measurableSet.nullMeasurableSet]
  calc
    _ ≤ ν (T ∪ closure T \ T) := measure_mono (iUnion₂_subset fun l hl =>
      (triadicCell_subset_closure_triple_of_mem_neighbors a hr hl).trans
        (by rw [union_sdiff_self]; exact subset_union_right))
    _ ≤ ν T + ν (closure T \ T) := measure_union_le _ _
    _ = ν T := by rw [hT, add_zero]

end MatrixChaos.Spectra
