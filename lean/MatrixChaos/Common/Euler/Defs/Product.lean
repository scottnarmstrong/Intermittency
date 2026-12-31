module

public import MatrixChaos.Common.Euler.Defs.Partition
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.eulerProductRight
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Matrix

/-! # Euler products over a partition

`eulerProd B π` is the product `(Id + ΔB_{n-1}) ⋯ (Id + ΔB_0)` of the increments of a
matrix-valued process `B` over a list of times `π`, later increments on the left
(`sections/06-pf-brownian.tex`, Step 2, (e.pf.euler)). `eulerProduct` and the transpose of
`eulerProductRight` are the instances on uniform partitions.
-/

public section

open MeasureTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}

/-- `(Id + ΔB_{n-1}) ⋯ (Id + ΔB_0)` over `π`, later increments on the left. -/
@[expose] noncomputable def eulerProd (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (π : List ℝ≥0)
    (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((π.zip π.tail).reverse.map fun p => 1 + (B p.2 ω - B p.1 ω)).prod

variable (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)

/-- The product over a list with one time is the identity. -/
@[simp] theorem eulerProd_singleton (a : ℝ≥0) (ω : Ω) : eulerProd B [a] ω = 1 := rfl

/-- The product, splitting off the first step (the rightmost factor). -/
@[simp] theorem eulerProd_cons_cons (a b : ℝ≥0) (π : List ℝ≥0) (ω : Ω) :
    eulerProd B (a :: b :: π) ω = eulerProd B (b :: π) ω * (1 + (B b ω - B a ω)) := by
  simp [eulerProd]

/-- The product over a list cut at `s` is the product of the two pieces. -/
theorem eulerProd_append_cons (l r : List ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    eulerProd B (l ++ s :: r) ω = eulerProd B (s :: r) ω * eulerProd B (l ++ [s]) ω := by
  simp only [eulerProd, partition_zip_tail_append_cons l r s, List.reverse_append, List.map_append,
    List.prod_append, List.tail_cons]

/-- Adding one step at the end multiplies by its factor on the left. -/
theorem eulerProd_concat {π : List ℝ≥0} {a : ℝ≥0} (h : π.getLast? = some a) (b : ℝ≥0) (ω : Ω) :
    eulerProd B (π ++ [b]) ω = (1 + (B b ω - B a ω)) * eulerProd B π ω := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 h
  rw [List.append_assoc, List.singleton_append, eulerProd_append_cons]
  simp

/-- The product depends only on the increments of the driver along the partition. -/
theorem eulerProd_congr {Ω' : Type*} {B' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ} {π : List ℝ≥0}
    {ω : Ω} {ω' : Ω'} (h : ∀ p ∈ π.zip π.tail, B p.2 ω - B p.1 ω = B' p.2 ω' - B' p.1 ω') :
    eulerProd B π ω = eulerProd B' π ω' :=
  congrArg List.prod <| List.map_congr_left fun p hp => by rw [h p (List.mem_reverse.1 hp)]

/-- The product over translated times is the product for the driver restarted at `s`. -/
theorem eulerProd_map_add (s : ℝ≥0) (π : List ℝ≥0) (ω : Ω) :
    eulerProd B (π.map (s + ·)) ω = eulerProd (fun t ω => B (s + t) ω - B s ω) π ω := by
  simp [eulerProd, ← List.map_tail, List.zip_map, ← List.map_reverse, Function.comp_def]

/-- Splitting at an interior point: the product over a partition of `[0, s]` followed by a
partition of a further interval is the product of the two pieces, the second driven by
`B (s + ·) - B s` (used for restart, trees and Theorem 4.7). -/
theorem eulerProd_append {π₁ π₂ : List ℝ≥0} {s : ℝ≥0} (h₁ : π₁.getLast? = some s)
    (h₂ : π₂.head? = some 0) (ω : Ω) :
    eulerProd B (π₁ ++ π₂.tail.map (s + ·)) ω =
      eulerProd (fun t ω => B (s + t) ω - B s ω) π₂ ω * eulerProd B π₁ ω := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 h₁
  have e : s :: π₂.tail.map (s + ·) = π₂.map (s + ·) := by
    conv_rhs => rw [← List.cons_head?_tail h₂]
    simp
  rw [List.append_assoc, List.singleton_append, eulerProd_append_cons, e, eulerProd_map_add]

/-- Measurability for any `σ`-algebra which sees the increments along the partition. -/
theorem measurable_eulerProd {m : MeasurableSpace Ω} {π : List ℝ≥0}
    (h : ∀ p ∈ π.zip π.tail, Measurable[m] fun ω => B p.2 ω - B p.1 ω) :
    Measurable[m] (eulerProd B π) := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : (eulerProd B π) = fun ω =>
      (((π.zip π.tail).reverse.map fun p => fun ω => 1 + (B p.2 ω - B p.1 ω)).map
        fun f => f ω).prod := by
    funext ω
    simp [eulerProd, Function.comp_def]
  rw [this]
  refine List.measurable_fun_prod _ fun f hf => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
  exact (h p (List.mem_reverse.1 hp)).const_add 1

/-- The Euler product of (e.bm.mesh) is the product over the uniform partition for the driver `β G`. -/
theorem eulerProduct_eq_eulerProd (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (T : ℝ≥0)
    (N : ℕ) : eulerProduct G β T N = eulerProd (fun t ω => β • G t ω) (uniformPartition T N) := by
  funext ω
  simp only [eulerProduct, eulerProd, zip_tail_uniformPartition, ← List.map_reverse, List.map_map,
    meshIncrement, Function.comp_def, smul_sub]

/-- On the degenerate interval `[0, 0]` the uniform products are the identity. -/
@[simp] theorem eulerProd_uniformPartition_zero (N : ℕ) (ω : Ω) :
    eulerProd B (uniformPartition 0 N) ω = 1 := by
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_reverse, zip_tail_uniformPartition] at hp
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
  simp

/-- The transpose of the right Euler product is the (left) Euler product of the transposed
driver. -/
theorem transpose_eulerProductRight (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (T : ℝ≥0) (N : ℕ)
    (ω : Ω) :
    (eulerProductRight G T N ω)ᵀ = eulerProduct (fun t ω => (G t ω)ᵀ) 1 T N ω := by
  simp only [eulerProductRight, eulerProduct, transpose_list_prod, List.map_map,
    ← List.map_reverse]
  simp [Function.comp_def, meshIncrement, transpose_sub]

end MatrixChaos
