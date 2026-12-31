module

public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.obsRemV
public import AnomalousScaling.Frozen.Defs.obsRemW
public import AnomalousScaling.Frozen.Defs.obsChild
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Measurability of the cell observations and remainders -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

variable {d : ℕ} {n L' L m : ℤ}

theorem recurrence_measurable_parentCell
    (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) :
    Measurable (parentCell M hs y) := by
  let : NeZero d := neZero_of_model M
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
  exact measurable_cellMatrix M.nu_pos (by omega : n + 2 ≤ m)
    (sub_mem_cellIndex (x := 0) (by omega) (sub_mem_cellIndex (by omega) y.2 i.2.2)
      (by simpa only [sub_zero] using i.2.1)) a b

theorem recurrence_measurable_childCell
    (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) :
    Measurable (childCell M hs y) := by
  let : NeZero d := neZero_of_model M
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
  exact measurable_cellMatrix M.nu_pos (by omega : n + 2 ≤ L) (recurrence_childOffset_mem hs i y) a b

theorem recurrence_measurable_grandCell
    (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) :
    Measurable (grandCell M hs y) := by
  let : NeZero d := neZero_of_model M
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
  exact measurable_cellMatrix M.nu_pos hs.1 y.2 a b

theorem recurrence_aemeasurable_matMul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → Mat d} (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) :
    AEMeasurable (fun ω ↦ A ω * B ω) μ := by
  have hm : Measurable (fun z : Mat d × Mat d ↦ z.1 * z.2) := by
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
    change Measurable (fun z : Mat d × Mat d ↦ ∑ k, z.1 a k * z.2 k b)
    refine Finset.univ.measurable_fun_sum fun k _ ↦ ?_
    exact ((Matrix.measurable_apply (i := a) (j := k)).comp measurable_fst).mul
      ((Matrix.measurable_apply (i := k) (j := b)).comp measurable_snd)
  exact hm.comp_aemeasurable (hA.prodMk hB)

theorem recurrence_aemeasurable_matSub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → Mat d} (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) :
    AEMeasurable (fun ω ↦ A ω - B ω) μ := by
  have hm : Measurable (fun z : Mat d × Mat d ↦ z.1 - z.2) := by
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
    exact ((Matrix.measurable_apply (i := a) (j := b)).comp measurable_fst).sub
      ((Matrix.measurable_apply (i := a) (j := b)).comp measurable_snd)
  exact hm.comp_aemeasurable (hA.prodMk hB)

theorem recurrence_aemeasurable_transposeMul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → Mat d} {x : Ω → Vec d} (hA : AEMeasurable A μ) (hx : AEMeasurable x μ) :
    AEMeasurable (fun ω ↦ matVecMul (matTranspose (A ω)) (x ω)) μ := by
  refine AEMeasurable.of_eval fun i ↦ ?_
  change AEMeasurable (fun ω ↦ ∑ j, A ω j i * x ω j) μ
  exact Finset.univ.aemeasurable_fun_sum fun j _ ↦
    ((Matrix.measurable_apply (i := j) (j := i)).comp_aemeasurable hA).mul
      ((measurable_pi_apply j).comp_aemeasurable hx)

private theorem recurrence_aemeasurable_childFresh (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1)
    (hT : AEMeasurable (blockFresh M hs i) M.P.toMeasure) :
    AEMeasurable (fun ω ↦ childCell M hs y ω * (1 + blockFresh M hs i ω)) M.P.toMeasure :=
  recurrence_aemeasurable_matMul (recurrence_measurable_childCell M hs y).aemeasurable (hT.const_add 1)

theorem recurrence_aemeasurable_obsRemV (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1)
    (hT : AEMeasurable (blockFresh M hs i) M.P.toMeasure)
    (hP : AEMeasurable (laggedFactor M hs i) M.P.toMeasure) :
    AEMeasurable (obsRemV M hs e' y) M.P.toMeasure := by
  have hC := recurrence_aemeasurable_childFresh M hs i y hT
  have hG := recurrence_aemeasurable_matMul (recurrence_measurable_grandCell M hs y).aemeasurable hP
  change AEMeasurable (fun ω ↦ obsRemV M hs e' y ω) M.P.toMeasure
  simp only [obsRemV, remainderV]
  exact recurrence_aemeasurable_transposeMul (recurrence_aemeasurable_matSub hC hG)
    (aemeasurable_const (b := e'))

theorem recurrence_aemeasurable_obsRemW (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1)
    (hT : AEMeasurable (blockFresh M hs i) M.P.toMeasure)
    (hSlope : AEMeasurable (coarseSlope M hs i) M.P.toMeasure) :
    AEMeasurable (obsRemW M hs e' y) M.P.toMeasure := by
  have hC := recurrence_aemeasurable_childFresh M hs i y hT
  have hA := recurrence_aemeasurable_matSub (recurrence_measurable_parentCell M hs y).aemeasurable hC
  have hG := recurrence_aemeasurable_matMul (recurrence_measurable_grandCell M hs y).aemeasurable hSlope
  change AEMeasurable (fun ω ↦ obsRemW M hs e' y ω) M.P.toMeasure
  simp only [obsRemW, remainderW]
  exact recurrence_aemeasurable_transposeMul (recurrence_aemeasurable_matSub hA hG)
    (aemeasurable_const (b := e'))

theorem recurrence_aemeasurable_matInner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → Mat d} (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) :
    AEMeasurable (fun ω ↦ matInner (A ω) (B ω)) μ := by
  change AEMeasurable (fun ω ↦ ∑ i, ∑ j, A ω j i * B ω j i) μ
  refine Finset.univ.aemeasurable_fun_sum fun i _ ↦ Finset.univ.aemeasurable_fun_sum fun j _ ↦ ?_
  exact ((Matrix.measurable_apply (i := j) (j := i)).comp_aemeasurable hA).mul
    ((Matrix.measurable_apply (i := j) (j := i)).comp_aemeasurable hB)

end AnomalousScaling.Proof
