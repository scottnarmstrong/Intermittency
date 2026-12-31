module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Split.Start.Geom
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.Floor
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Faces

/-! # The partitions of space into half-open cells (Section 14.1, Steps 2f and 3)

Source: `sections/14b-one.tex:128-130, 142`. The sets `{cellOf m x = z}` partition the space, and the
partitions of two scales are nested. If the faces of the cells are `τ`-null, they agree with the open
cells up to null sets. -/

public section

open MeasureTheory Filter Topology Set Homogenization AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Pair

variable {d : ℕ}

/-- The half-open cell of scale `m` and index `z`. -/
@[expose] def halfCell (m : ℤ) (z : Fin d → ℤ) : Set (Vec d) := {x | cellOf m x = z}

theorem mem_halfCell_self (m : ℤ) (x : Vec d) : x ∈ halfCell m (cellOf m x) := rfl

theorem measurableSet_halfCell (m : ℤ) (z : Fin d → ℤ) : MeasurableSet (halfCell m z) :=
  gndesc_measurable_cellOf m (measurableSet_singleton z)

theorem halfCell_subset_closedBall (m : ℤ) (x : Vec d) :
    halfCell m (cellOf m x) ⊆ Metric.closedBall x ((3 : ℝ) ^ m) := by
  intro y hy
  have h1 := Cells.mem_closure_cube_cellOf m x
  have h2 := Cells.mem_closure_cube_cellOf m y
  rw [show cellOf m y = cellOf m x from hy] at h2
  rw [Dimension.closure_cube_eq, Metric.mem_closedBall] at h1 h2
  refine Metric.mem_closedBall.2 ((dist_triangle_right _ _ _).trans ((add_le_add h2 h1).trans_eq ?_))
  ring

variable {τ : Measure (Vec d)}

theorem ae_cellOf_eq_iff (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0) :
    ∀ᵐ x ∂τ, ∀ (m : ℤ) (z : Fin d → ℤ), x ∈ halfCell m z ↔ x ∈ cube (latticePt m z) m := by
  filter_upwards [Cells.ae_exists_mem_cube hτ] with x hx m z
  refine ⟨fun h ↦ ?_, cellOf_eq_of_mem⟩
  obtain ⟨w, hw⟩ := hx m
  rwa [← show cellOf m x = z from h, cellOf_eq_of_mem hw]

theorem measure_halfCell_inter
    (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0) (m : ℤ)
    (z : Fin d → ℤ) (E : Set (Vec d)) : τ (halfCell m z ∩ E) = τ (cube (latticePt m z) m ∩ E) :=
  measure_congr (eventuallyEqSet_iff.2 ((ae_cellOf_eq_iff hτ).mono fun _ h ↦ and_congr_left' (h m z)))

theorem measure_halfCell
    (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0) (m : ℤ)
    (z : Fin d → ℤ) : τ (halfCell m z) = τ (cube (latticePt m z) m) :=
  measure_congr (eventuallyEqSet_iff.2 ((ae_cellOf_eq_iff hτ).mono fun _ h ↦ h m z))

theorem volume_frontier_cube (n : ℤ) (z : Fin d → ℤ) :
    volume (frontier (cube (latticePt n z : Vec d) n)) = 0 := by
  rw [Dimension.cube_eq_ball]
  exact (convex_ball _ _).addHaar_frontier volume

theorem volume_halfCell (m : ℤ) (z : Fin d → ℤ) :
    volume (halfCell m z : Set (Vec d)) = ENNReal.ofReal ((3 : ℝ) ^ m) ^ d := by
  rw [measure_halfCell volume_frontier_cube, Dimension.cube_eq_ball, Real.volume_pi_ball _ (by positivity)]
  rw [mul_div_cancel₀ _ two_ne_zero, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]

/-- An integral is the sum of the integrals over the cells of a scale. -/
theorem lintegral_eq_tsum_halfCell (m : ℤ) (f : Vec d → ℝ≥0∞) :
    ∫⁻ x, f x ∂τ = ∑' z, ∫⁻ x in halfCell m z, f x ∂τ := by
  have hU : (univ : Set (Vec d)) = ⋃ z, halfCell m z := by ext; simp [halfCell]
  rw [← setLIntegral_univ, hU, lintegral_iUnion (measurableSet_halfCell m)]
  exact fun z w hzw ↦ disjoint_left.2 fun x (hx : _ = _) (hx' : _ = _) ↦ hzw (hx.symm.trans hx')

theorem measure_eq_tsum_halfCell (m : ℤ) {E : Set (Vec d)} (hE : MeasurableSet E) :
    τ E = ∑' z, τ (E ∩ halfCell m z) := by
  rw [← setLIntegral_one, ← lintegral_indicator hE, lintegral_eq_tsum_halfCell m]
  refine tsum_congr fun z ↦ ?_
  rw [lintegral_indicator hE, setLIntegral_one, Measure.restrict_apply hE]

end ScalarMultifractal.One.Pair
