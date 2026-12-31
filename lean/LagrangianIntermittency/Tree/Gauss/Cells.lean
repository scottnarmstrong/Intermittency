module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Root.Near.Radius
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Topology.Metrizable.Uniformity
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Genealogy.Translated.Polar

/-! # The cells of Lemma 16.1 and the variables in them

`sections/13-tree.tex:8, 12, 17`. The event `x ∈ cells of 𝒞_n(□_{m-2})` (`treeCellSet`, a set of full measure
in `□_{m-2}`), the matrices `(𝔹_Q, 𝕐_Q)` of the cell containing a point (`treeCellData`), the variables
`(𝔹_{Q_j}, 𝕐_{Q_j}, √2 |𝔹_{Q_j} ξ| Z_j)_j` (`treeMark`), and the integrand `1_{G_in} g(…)` of `e.tree.gauss`
(`treeTest`), measurable in the shells and in the points. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d r : ℕ}

/-- The points lying in a cell of `𝒞_n(□_{m-2})`. The event `G_in` of Lemma 16.1 is
`∀ j, x_j ∈ treeCellSet d n m`. -/
@[expose] def treeCellSet (d : ℕ) (n m : ℤ) : Set (Vec d) :=
  {x | x ∈ cube (latticePt n (cellOf n x)) n ∧ cellOf n x ∈ cellIndex d n (m - 2)}

/-- The points lying in a cell are the union of the open cells of `𝒞_n(□_{m-2})`. -/
theorem treeCellSet_eq_biUnion (n m : ℤ) :
    treeCellSet d n m = ⋃ z ∈ cellIndex d n (m - 2), cube (latticePt n z) n := by
  ext x
  simp only [treeCellSet, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · exact fun h ↦ ⟨cellOf n x, h.2, h.1⟩
  · rintro ⟨z, hz, hx⟩
    rw [cellOf_eq_of_mem hx]
    exact ⟨hx, hz⟩

/-- The union of the cells is measurable. -/
theorem measurableSet_treeCellSet (n m : ℤ) : MeasurableSet (treeCellSet d n m) := by
  rw [treeCellSet_eq_biUnion]
  exact MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ measurableSet_cube _ _

/-- The cells of `𝒞_n(□_{m-2})` fill `□_{m-2}` up to a null set (their boundaries). -/
theorem treeCellSet_ae_eq {n m : ℤ} (hn : n ≤ m - 2) :
    treeCellSet d n m =ᵐ[volume] cube (0 : Vec d) (m - 2) := by
  rw [treeCellSet_eq_biUnion]
  refine Filter.EventuallyEq.symm ?_
  have h := (cube_cellPartition (d := d) hn 0).2.2
  simp only [zero_add] at h
  exact h

/-- A cell-indexed family of a.e. measurable functions, read at the cell of `f a`, has a jointly
Borel version `H (ω, a)`, equal to it for `P`-a.e. `ω` and all `a`. -/
theorem lltree_exists_borel_cellOf {Ω β α : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace α] (P : Measure Ω) (n : ℤ) {G : (Fin d → ℤ) → Ω → β}
    (hG : ∀ z, AEMeasurable (G z) P) {f : α → Vec d} (hf : Measurable f) :
    ∃ H : Ω × α → β, Measurable H ∧ ∀ᵐ ω ∂P, ∀ a, G (cellOf n (f a)) ω = H (ω, a) := by
  choose G' hG'm hG'e using hG
  exact ⟨fun p ↦ G' (cellOf n (f p.2)) p.1,
    (measurable_from_prod_countable_right (f := fun q : (Fin d → ℤ) × Ω ↦ G' q.1 q.2) hG'm).comp
      (((gndesc_measurable_cellOf n).comp (hf.comp measurable_snd)).prodMk measurable_fst),
    (ae_all_iff.2 hG'e).mono fun ω hω a ↦ hω _⟩

/-- The matrices `(𝔹_Q, 𝕐_Q)` of the cell `Q ∈ 𝒞_n(□_{m-2})` containing `x`, and `0` if the cell
of `x` is not one of these. -/
@[expose] def treeCellData [NeZero d] (M : ABKModel d) (m n : ℤ) (x : Vec d)
    (ω : ℤ → ShellField d) : Mat d × Mat d :=
  open scoped Classical in
  if cellOf n x ∈ cellIndex d n (m - 2) then
    (cubeMatrix M.nu_pos m 0 (cube (latticePt n (cellOf n x)) n) ω,
      energyTensor M m (cube (latticePt n (cellOf n x)) n) ω)
  else 0

/-- The cell matrices are a.e. measurable jointly in the shells and in the point. -/
theorem aemeasurable_treeCellData [NeZero d] (M : ABKModel d) {m n : ℤ} (hn : n ≤ m - 2)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] {f : α → Vec d} (hf : Measurable f) :
    AEMeasurable (fun p : (ℤ → ShellField d) × α ↦ treeCellData M m n (f p.2) p.1)
      (M.P.toMeasure.prod μ) := by
  classical
  set G : (Fin d → ℤ) → (ℤ → ShellField d) → Mat d × Mat d := fun z ω ↦
    if z ∈ cellIndex d n (m - 2) then
      (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω,
        energyTensor M m (cube (latticePt n z) n) ω)
    else 0 with hG
  have hmeas : ∀ z, AEMeasurable (G z) M.P.toMeasure := fun z ↦ by
    by_cases hz : z ∈ cellIndex d n (m - 2)
    · have hQ : cube (latticePt n z) n ⊆ cube (0 : Vec d) m :=
        (gncells_cube_sub hn hz).trans (gnsplit_cube_mono (by omega))
      simp only [hG, hz, ite_true]
      refine (gndesc_aemeasurable_cubeMatrix M m 0 (measurableSet_cube _ _) hQ).prodMk ?_
      exact (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
        gncells_measurable_energyTensor M m n _ hQ a b).aemeasurable
    · simp only [hG, hz, ite_false]; exact aemeasurable_const
  obtain ⟨H, hH, hall⟩ := lltree_exists_borel_cellOf (d := d) M.P.toMeasure n hmeas hf
  refine hH.aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall] with p hp
  exact (hp p.2).symm

/-- The variables `(𝔹_j, 𝕐_j, √2 |𝔹_j ξ| Z_j)_j` built from the matrices `c_j = (𝔹_j, 𝕐_j)` and the
numbers `Z_j`. -/
@[expose] def treeMark (ξ : Vec d) (c : Fin r → Mat d × Mat d) (z : Fin r → ℝ) :
    Fin r → Mat d × Mat d × ℝ :=
  fun j ↦ ((c j).1, (c j).2, Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (c j).1 ξ) * z j)

/-- `treeMark` is continuous in the matrices and the numbers `Z_j`. -/
theorem continuous_treeMark (ξ : Vec d) :
    Continuous fun p : (Fin r → Mat d × Mat d) × (Fin r → ℝ) ↦ treeMark ξ p.1 p.2 := by
  refine continuous_pi fun j ↦ ?_
  have hc : Continuous fun p : (Fin r → Mat d × Mat d) × (Fin r → ℝ) ↦ p.1 j :=
    (continuous_apply j).comp continuous_fst
  have hz : Continuous fun p : (Fin r → Mat d × Mat d) × (Fin r → ℝ) ↦ p.2 j :=
    (continuous_apply j).comp continuous_snd
  have hmv : Continuous fun A : Mat d ↦ matVecMul A ξ :=
    continuous_pi fun a ↦ continuous_finsetSum _ fun b _ ↦
      (continuous_id.matrix_elem a b).mul continuous_const
  exact hc.fst.prodMk (hc.snd.prodMk
    ((continuous_const.mul (Root.rootNear_continuous_vecNorm.comp (hmv.comp hc.fst))).mul hz))

/-- The integrand `1_{G_in} g((𝔹_{Q_j}, 𝕐_{Q_j}, √2 |𝔹_{Q_j} ξ| Z_j)_j)` of `e.tree.gauss`, as a
function of the points `x_j`, the shells and the numbers `Z_j`. -/
@[expose] def treeTest [NeZero d] (M : ABKModel d) (m n : ℤ) (ξ : Vec d)
    (g : (Fin r → Mat d × Mat d × ℝ) →ᵇ ℝ) (X : Fin r → Vec d) (ω : ℤ → ShellField d)
    (z : Fin r → ℝ) : ℝ :=
  Set.indicator {X : Fin r → Vec d | ∀ j, X j ∈ treeCellSet d n m}
    (fun X ↦ g (treeMark ξ (fun j ↦ treeCellData M m n (X j) ω) z)) X

/-- The integrand of `e.tree.gauss` is bounded by `‖g‖`. -/
theorem norm_treeTest_le [NeZero d] (M : ABKModel d) (m n : ℤ) (ξ : Vec d)
    (g : (Fin r → Mat d × Mat d × ℝ) →ᵇ ℝ) (X : Fin r → Vec d) (ω : ℤ → ShellField d)
    (z : Fin r → ℝ) : ‖treeTest M m n ξ g X ω z‖ ≤ ‖g‖ :=
  (norm_indicator_le_norm_self _ _).trans (g.norm_coe_le_norm _)

/-- The integrand of `e.tree.gauss` is a.e. strongly measurable jointly in the shells and in any
parameter on which the points and the numbers `Z_j` depend measurably. -/
theorem aestronglyMeasurable_treeTest [NeZero d] (M : ABKModel d) {m n : ℤ} (hn : n ≤ m - 2)
    (ξ : Vec d) (g : (Fin r → Mat d × Mat d × ℝ) →ᵇ ℝ) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {X : α → Fin r → Vec d} (hX : Measurable X) {z : α → Fin r → ℝ}
    (hz : Measurable z) :
    AEStronglyMeasurable (fun p : (ℤ → ShellField d) × α ↦ treeTest M m n ξ g (X p.2) p.1 (z p.2))
      (M.P.toMeasure.prod μ) := by
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hc : AEMeasurable (fun p : (ℤ → ShellField d) × α ↦ fun j ↦ treeCellData M m n (X p.2 j) p.1)
      (M.P.toMeasure.prod μ) :=
    AEMeasurable.of_eval fun j ↦
      aemeasurable_treeCellData M hn μ (f := fun a ↦ X a j) ((measurable_pi_apply j).comp hX)
  have hg : AEStronglyMeasurable (fun p : (ℤ → ShellField d) × α ↦
      g (treeMark ξ (fun j ↦ treeCellData M m n (X p.2 j) p.1) (z p.2))) (M.P.toMeasure.prod μ) :=
    (g.continuous.comp (continuous_treeMark ξ)).comp_aestronglyMeasurable
      (hc.aestronglyMeasurable.prodMk (hz.comp measurable_snd).aestronglyMeasurable)
  have hS : MeasurableSet {p : (ℤ → ShellField d) × α | ∀ j, X p.2 j ∈ treeCellSet d n m} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      ((measurable_pi_apply j).comp (hX.comp measurable_snd)) (measurableSet_treeCellSet n m)
  exact hg.indicator hS

end

end LagrangianIntermittency.Tree
