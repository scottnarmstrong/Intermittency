module

public import SpontaneousStochasticity.LocalBlock.AssignedCells
public import SpontaneousStochasticity.LocalBlock.GroupNeighbors
import SpontaneousStochasticity.LocalBlock.NeighborCounts
import SpontaneousStochasticity.LocalBlock.NeighborTranslation

/-! # The assigned physical child centers of a parent -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization

/-- The assigned indices written as actual centers in the physical
child lattice. -/
@[expose] noncomputable def localBlock_groupCenters {d : ℕ} (M : ℕ) (b L : ℝ)
    (a : Fin d → ℤ) : Finset (Vec d) :=
  (localBlock_assignedChildren M b L a).image (fun l => b • fun i => (l i : ℝ))

/-- The assigned group always has at most the interior child count. -/
theorem localBlock_groupCenters_card_le {d : ℕ} (M : ℕ) (b L : ℝ) (a : Fin d → ℤ) :
    (localBlock_groupCenters M b L a).card ≤ (2 * M + 1) ^ d := by
  classical
  refine Finset.card_image_le.trans ?_
  rw [← localBlock_card_childIndices M a]
  exact Finset.card_filter_le _ _

/-- Every assigned center lies between the coordinate faces of its
parent, including for exterior parents. -/
theorem localBlock_groupCenters_bounds {d : ℕ} (M : ℕ) {b L : ℝ} (hb : 0 < b) (a : Fin d → ℤ) :
    let B := b * (2 * (M : ℝ) + 1)
    let z : Vec d := B • fun i => (a i : ℝ)
    ∀ x ∈ localBlock_groupCenters M b L a, ∀ i, z i - B / 2 ≤ x i ∧ x i ≤ z i + B / 2 := by
  classical
  intro B z x hx i
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
  have hh := localBlock_mem_childIndices.mp (Finset.mem_of_mem_filter l hl) i
  change B * (a i : ℝ) - B / 2 ≤ b * (l i : ℝ) ∧ b * (l i : ℝ) ≤ B * (a i : ℝ) + B / 2
  have hL := mul_le_mul_of_nonneg_left hh.1 hb.le
  have hU := mul_le_mul_of_nonneg_left hh.2.le hb.le
  rw [mul_sub, ← mul_assoc, ← mul_div_assoc] at hL
  rw [mul_add, ← mul_assoc, ← mul_div_assoc] at hU
  exact ⟨hL, hU⟩

/-- An interior group is exactly the translate of the reference child
grid. Translation is by the same parent vertex used for the raw sample
action. -/
theorem localBlock_groupCenters_interior {d : ℕ} (M : ℕ) {b L : ℝ} (hb : 0 < b)
    (a : Fin d → ℤ) :
    let B := b * (2 * (M : ℝ) + 1)
    let z : Vec d := B • fun i => (a i : ℝ)
    openCube z B ⊆ openCube 0 L →
    openCube (0 : Vec d) B ⊆ openCube 0 L →
    localBlock_groupCenters M b L a = (localBlock_groupCenters M b L 0).image (· + z) := by
  intro B z hsub h0
  have hsub₀ : openCube (fun i => B * ((0 : Fin d → ℤ) i : ℝ)) B ⊆ openCube 0 L := by
    have eq : (fun i => B * ((0 : Fin d → ℤ) i : ℝ)) = (0 : Vec d) := by
      funext i
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero]
    rwa [eq]
  rw [localBlock_groupCenters, localBlock_assignedChildren_eq_of_subset hb a hsub,
    localBlock_groupCenters, localBlock_assignedChildren_eq_of_subset hb 0 hsub₀]
  let e (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
  let c : Fin d → ℤ := fun i => (2 * (M : ℤ) + 1) * a i
  have hc : e c = z := by
    funext i
    change b * ((c i : ℤ) : ℝ) = B * (a i : ℝ)
    dsimp only [c, B]
    push_cast
    ring
  have h0' : localBlock_childIndices M (0 : Fin d → ℤ) = localBlock_parentGrid d M := by
    ext l
    rw [localBlock_childIndices, Finset.mem_map]
    simp only [Pi.zero_apply, mul_zero]
    constructor
    · rintro ⟨i, hi, h⟩
      change i + 0 = l at h
      rw [add_zero] at h
      exact h ▸ hi
    · intro h
      exact ⟨l, h, add_zero _⟩
  rw [h0', localBlock_childIndices, Finset.map_eq_image, Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro l _
  change e (l + c) = e l + z
  exact (localBlock_fineCenter_add b l c).trans (congrArg (e l + ·) hc)

end SpontaneousStochasticity.LocalBlock
