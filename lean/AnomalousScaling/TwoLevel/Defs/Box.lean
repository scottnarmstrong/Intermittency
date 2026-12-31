module

public import AnomalousScaling.Frozen.Defs.cube
public import Homogenization.Geometry.ConvexDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Homogenization.Geometry.CubeMeasure

/-!
# Boxes

AZ `sections/09-two-levels.tex:9`: a box of scale `i` is a product of open intervals with lengths
in `[3^i / 4, 3^i]`. Cubes are boxes, and `(x + □_l) ∩ Ξ` is a box for a point `x` of a cube `Ξ`
(`09:107`).
-/

public section

open MeasureTheory Homogenization
open scoped Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {U : Set (Vec d)} {i : ℤ}

/-- A box of scale `i`: a product of open intervals with lengths in `[3^i / 4, 3^i]`
(`09:9`). -/
@[expose] def IsBox (U : Set (Vec d)) (i : ℤ) : Prop :=
  ∃ a b : Vec d, U = Set.univ.pi (fun k ↦ Set.Ioo (a k) (b k)) ∧
    ∀ k, (3 : ℝ) ^ i / 4 ≤ b k - a k ∧ b k - a k ≤ (3 : ℝ) ^ i

/-- A cube is the product of its coordinate intervals. -/
theorem chain_cube_eq_pi (x : Vec d) (l : ℤ) :
    cube x l = Set.univ.pi fun a ↦ Set.Ioo (x a - (3 : ℝ) ^ l / 2) (x a + (3 : ℝ) ^ l / 2) := by
  ext w
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff, Set.mem_univ_pi]
  refine forall_congr' fun a ↦ ?_
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]

/-- The volume of a cube. -/
theorem chain_volume_cube (x : Vec d) (l : ℤ) : (volume (cube x l)).toReal = ((3 : ℝ) ^ l) ^ d := by
  rw [cube, measure_vadd, volume_openCubeSet_toReal]
  rfl

/-- Cubes of scale `l` are boxes of scale `l`. -/
theorem isBox_cube (x : Vec d) (l : ℤ) : IsBox (cube x l) l := by
  refine ⟨_, _, chain_cube_eq_pi x l, fun k ↦ ?_⟩
  have h : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  constructor <;> linarith only [h]

/-- `(x + □_l) ∩ Ξ` is a box of scale `min {l, m}` for a point `x` of a cube `Ξ` of scale `m`
(`09:107`). -/
theorem isBox_cube_inter {x z : Vec d} {m : ℤ} (hx : x ∈ cube z m) (l : ℤ) :
    IsBox (cube x l ∩ cube z m) (min l m) := by
  rw [chain_cube_eq_pi] at hx
  refine ⟨fun k ↦ max (x k - (3 : ℝ) ^ l / 2) (z k - (3 : ℝ) ^ m / 2),
    fun k ↦ min (x k + (3 : ℝ) ^ l / 2) (z k + (3 : ℝ) ^ m / 2), ?_, fun k ↦ ?_⟩
  · rw [chain_cube_eq_pi, chain_cube_eq_pi, ← Set.pi_inter_distrib]
    simp only [Set.Ioo_inter_Ioo]
  have hk := hx k (Set.mem_univ k)
  obtain ⟨h1, h2⟩ := hk
  have hl : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  have hm : (0 : ℝ) < (3 : ℝ) ^ m := zpow_pos three_pos _
  rcases le_or_gt l m with h | h
  · have hlm : (3 : ℝ) ^ l ≤ (3 : ℝ) ^ m := zpow_le_zpow_right₀ (by norm_num) h
    rw [min_eq_left h]
    constructor
    · rw [le_sub_iff_add_le]
      refine le_min ?_ ?_ <;> rw [← le_sub_iff_add_le'] <;> refine max_le ?_ ?_ <;>
        linarith only [h1, h2, hl, hm, hlm]
    · refine (sub_le_sub (min_le_left _ _) (le_max_left _ _)).trans_eq ?_
      ring
  · have hlm : 3 * (3 : ℝ) ^ m ≤ (3 : ℝ) ^ l := by
      rw [← zpow_one_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by lia)
    rw [min_eq_right h.le]
    constructor
    · rw [le_sub_iff_add_le]
      refine le_min ?_ ?_ <;> rw [← le_sub_iff_add_le'] <;> refine max_le ?_ ?_ <;>
        linarith only [h1, h2, hl, hm, hlm]
    · refine (sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans_eq ?_
      ring

private theorem IsBox.length_pos {a b : Vec d}
    (h : ∀ k, (3 : ℝ) ^ i / 4 ≤ b k - a k ∧ b k - a k ≤ (3 : ℝ) ^ i) (k : Fin d) : a k < b k := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ i := zpow_pos three_pos _
  linarith only [h3, (h k).1]

/-- Boxes are open bounded convex domains. -/
theorem IsBox.isDomain (hU : IsBox U i) : IsOpenBoundedConvexDomain U := by
  obtain ⟨a, b, rfl, -⟩ := hU
  have hb : Bornology.IsBounded (Set.univ.pi fun k ↦ Set.Ioo (a k) (b k)) :=
    Bornology.IsBounded.pi fun k ↦ Metric.isBounded_Ioo _ _
  obtain ⟨R, hR, h⟩ := hb.exists_pos_norm_le
  exact ⟨isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo,
    ⟨R, hR, fun x hx k ↦ (norm_le_pi_norm x k).trans (h x hx)⟩,
    convex_pi fun k _ ↦ convex_Ioo _ _⟩

theorem IsBox.measurableSet (hU : IsBox U i) : MeasurableSet U := by
  obtain ⟨a, b, rfl, -⟩ := hU
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

theorem IsBox.isBounded (hU : IsBox U i) : Bornology.IsBounded U := by
  obtain ⟨a, b, rfl, -⟩ := hU
  exact Bornology.IsBounded.pi fun k ↦ Metric.isBounded_Ioo _ _

theorem IsBox.volume_toReal_pos (hU : IsBox U i) : 0 < (volume U).toReal := by
  obtain ⟨a, b, rfl, h⟩ := hU
  have hab := IsBox.length_pos h
  rw [Real.volume_pi_Ioo_toReal fun k ↦ (hab k).le]
  exact Finset.prod_pos fun k _ ↦ sub_pos.2 (hab k)

end AnomalousScaling.TwoLevel
