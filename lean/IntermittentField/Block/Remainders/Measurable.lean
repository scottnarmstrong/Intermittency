module

public import AnomalousScaling.Frozen.Defs.remainderV
public import AnomalousScaling.Frozen.Defs.remainderW
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import IntermittentField.Block.Objects.Basic
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Block.Objects.Sig
import IntermittentField.Block.Remainders.Columns
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Sampling

/-! # Measurability of the block remainders and their column sums

The remainders `R^v_{i,y}`, `R^w_{i,y}` and the correction `Q_{W'_i,y} Σ_i` are random matrices, and the
pair-cell averages of their squared columns are measurable in the environment.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ} {n L' L m : ℤ} {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_mat_mul {X Y : Ω → Mat d} (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω ↦ X ω * Y ω := by
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ ↦
    ((measurable_pi_apply k).comp ((measurable_pi_apply a).comp hX)).mul
      ((measurable_pi_apply b).comp ((measurable_pi_apply k).comp hY))

private theorem measurable_mat_sub {X Y : Ω → Mat d} (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω ↦ X ω - Y ω := by
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
  simp only [Matrix.sub_apply]
  exact ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hX)).sub
    ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hY))

private theorem measurable_one_add {X : Ω → Mat d} (hX : Measurable X) :
    Measurable fun ω ↦ 1 + X ω := by
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
  simp only [Matrix.add_apply]
  exact measurable_const.add ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hX))

/-- The squared columns `|Xᵗ e_α|²` of a random matrix are measurable. -/
theorem bkrem_measurable_sq {X : Ω → Mat d} (hX : Measurable X) (α : Fin d) :
    Measurable fun ω ↦ vecNorm (matVecMul (matTranspose (X ω)) (Pi.single α 1)) ^ 2 := by
  simp only [bkrem_vecNorm_sq_transpose_single]
  exact Finset.measurable_fun_sum _ fun j _ ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply α).comp hX)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply α).comp hX))

/-- A pair-cell average of measurable observables is measurable. -/
theorem bkrem_measurable_pairCellAvg {f : Ω → ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ}
    (hf : ∀ i y, Measurable fun ω ↦ f ω i y) : Measurable fun ω ↦ pairCellAvg (f ω) := by
  classical
  let : Fintype (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) :=
    @Fintype.ofFinite _ (Proof.finite_pairCellSigma d n L' L m)
  simp only [Proof.pairCellAvg_eq_sum]
  exact (Finset.measurable_fun_sum _ fun z _ ↦ hf z.1 z.2).div_const _

variable (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)

/-- The fresh matrix of a child is a random matrix. -/
theorem bkrem_measurable_blockFresh (i : pairIndex d n L' L m) : Measurable (blockFresh M hs i) := by
  rw [← bkobj_eq_blockFresh M hs i]
  exact bkobj_measurable_T M m L _

/-- The lagged factor is a random matrix. -/
theorem bkrem_measurable_laggedFactor (i : pairIndex d n L' L m) :
    Measurable (laggedFactor M hs i) := by
  rw [← bkobj_eq_laggedFactor M hs i]
  exact bkobj_measurable_P M m L L' _

/-- The coarse slope is a random matrix. -/
theorem bkrem_measurable_coarseSlope (i : pairIndex d n L' L m) :
    Measurable (coarseSlope M hs i) := by
  rw [← bkobj_eq_coarseSlope M hs i]
  exact bkobj_measurable_Sig M m L L' _

private theorem measurable_childCell {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) :
    Measurable (childCell M hs y) := by
  have := neZero_of_model M
  exact Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ measurable_cellMatrix M.nu_pos _ _ a b

private theorem measurable_grandCell {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) :
    Measurable (grandCell M hs y) := by
  have := neZero_of_model M
  exact Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ measurable_cellMatrix M.nu_pos _ _ a b

private theorem measurable_parentCell {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) :
    Measurable (parentCell M hs y) := by
  have := neZero_of_model M
  exact Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ measurable_cellMatrix M.nu_pos _ _ a b

/-- The remainder `R^v_{i,y}` is a random matrix. -/
theorem bkrem_measurable_remainderV (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
    Measurable (remainderV M hs y) :=
  measurable_mat_sub (measurable_mat_mul (measurable_childCell M hs y)
    (measurable_one_add (bkrem_measurable_blockFresh M hs i)))
    (measurable_mat_mul (measurable_grandCell M hs y) (bkrem_measurable_laggedFactor M hs i))

/-- The remainder `R^w_{i,y}` is a random matrix. -/
theorem bkrem_measurable_remainderW (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
    Measurable (remainderW M hs y) :=
  measurable_mat_sub (measurable_mat_sub (measurable_parentCell M hs y)
    (measurable_mat_mul (measurable_childCell M hs y)
      (measurable_one_add (bkrem_measurable_blockFresh M hs i))))
    (measurable_mat_mul (measurable_grandCell M hs y) (bkrem_measurable_coarseSlope M hs i))

/-- The correction `Q_{W'_i,y} Σ_i` is a random matrix. -/
theorem bkrem_measurable_grandSlope (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
    Measurable fun ω ↦ grandCell M hs y ω * coarseSlope M hs i ω :=
  measurable_mat_mul (measurable_grandCell M hs y) (bkrem_measurable_coarseSlope M hs i)

end IntermittentField
