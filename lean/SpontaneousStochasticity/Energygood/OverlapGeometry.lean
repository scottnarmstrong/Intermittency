module

public import Homogenization.Sobolev.Fractional.OverlapCount
public import Homogenization.Geometry.TriadicCubeTranslation
import Homogenization.Geometry.CubeColoring
import Homogenization.Book.Ch02.MultiscaleEllipticity

/-! # Alignment of overlap subpartitions with the ordinary triadic grid -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization

/-- An overlap cube is the translate of the next larger origin cube by
the center of its ordinary lattice cell. -/
theorem block_overlap_cubeSet_eq_translate {d : ℕ} (S : TriadicCube d) :
    ScalarOverlap.cubeSet S =
      translateSet (triadicCubeShift S) (cubeSet (originCube d (S.scale + 1))) := by
  ext x
  rw [mem_translateSet_iff_sub_mem, mem_cubeSet_originCube_iff]
  change (∀ i, ((S.index i : ℝ) - 3 / 2) * (3 : ℝ) ^ S.scale ≤ x i ∧
      x i < ((S.index i : ℝ) + 3 / 2) * (3 : ℝ) ^ S.scale) ↔ _
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
  simp only [Pi.sub_apply, triadicCubeShift, cubeScaleFactor]
  constructor <;> intro hx i <;> have H := hx i <;>
    exact ⟨by linarith only [H.1], by linarith only [H.2]⟩

private theorem block_cubeSet_nonempty {d : ℕ} (Q : TriadicCube d) :
    (cubeSet Q).Nonempty :=
  (Homogenization.Book.Ch02.openCubeSet_nonempty Q).mono (openCubeSet_subset_cubeSet Q)

private theorem block_mem_descendants_of_scale_subset {d : ℕ} {Q R : TriadicCube d}
    {j : ℕ} (hj : R.scale = Q.scale - (j : ℤ)) (h : cubeSet R ⊆ cubeSet Q) :
    R ∈ descendantsAtDepth Q j := by
  obtain ⟨x, hx⟩ := block_cubeSet_nonempty R
  obtain ⟨S, hS, hxs⟩ := exists_mem_descendantsAtDepth_of_mem_cubeSet j (h hx)
  have he : R = S := by
    by_contra hn
    have H := disjoint_cubeSet_of_scale_eq_of_ne (hj.trans (scale_eq_sub_of_mem_descendantsAtDepth hS).symm) hn
    exact Set.disjoint_left.mp H hx hxs
  exact he ▸ hS

/-- A positive-depth descendant of the centered overlap cube aligns
with an ordinary descendant of the original parent after translation.
The root of the overlap itself need not be an ordinary triadic cube. -/
theorem block_overlap_descendant_translates {d : ℕ} {Q S R : TriadicCube d}
    {j : ℕ} (l : ℕ) (hS : S ∈ ScalarOverlap.centersAtDepth Q j)
    (hR : R ∈ descendantsAtDepth (originCube d (S.scale + 1)) (l + 1)) :
    let T := translateCube (fun i => (3 : ℤ) ^ l * S.index i) R
    T ∈ descendantsAtDepth Q (j + 1 + l) ∧
      cubeSet T = translateSet (triadicCubeShift S) (cubeSet R) := by
  intro T
  have hr : R.scale = S.scale - (l : ℤ) := by
    have H := scale_eq_sub_of_mem_descendantsAtDepth hR
    change R.scale = S.scale + 1 - ((l + 1 : ℕ) : ℤ) at H
    omega
  have ht : T.scale = R.scale := rfl
  have hshift : triadicCubeShift T = triadicCubeShift S + triadicCubeShift R := by
    funext i
    change ((R.index i + (3 : ℤ) ^ l * S.index i : ℤ) : ℝ) * (3 : ℝ) ^ R.scale =
      ((S.index i : ℤ) : ℝ) * (3 : ℝ) ^ S.scale + ((R.index i : ℤ) : ℝ) * (3 : ℝ) ^ R.scale
    push_cast
    rw [add_mul, mul_comm ((3 : ℝ) ^ l), mul_assoc,
      ← zpow_natCast (3 : ℝ) l, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      show (l : ℤ) + R.scale = S.scale by omega, add_comm]
  have he : cubeSet T = translateSet (triadicCubeShift S) (cubeSet R) := by
    rw [cubeSet_eq_translateSet_originCube_of_triadicCube T,
      cubeSet_eq_translateSet_originCube_of_triadicCube R, hshift, ht]
    ext x
    simp only [mem_translateSet_iff_sub_mem, sub_add_eq_sub_sub]
  refine ⟨block_mem_descendants_of_scale_subset ?_ ?_, he⟩
  · have hs := scale_eq_sub_of_mem_descendantsAtDepth
      (ScalarOverlap.mem_descendantsAtDepth_of_mem_centersAtDepth hS)
    omega
  · rw [he]
    intro x hx
    apply ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hS
    rw [block_overlap_cubeSet_eq_translate, mem_translateSet_iff_sub_mem]
    exact cubeSet_subset_of_mem_descendantsAtDepth hR (mem_translateSet_iff_sub_mem.1 hx)

end SpontaneousStochasticity.Energygood
